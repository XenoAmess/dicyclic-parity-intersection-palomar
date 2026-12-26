module

public import Std

@[expose] public section
section -- Counts

/-!
Finite counts in an enumerated lattice. A subgroup is a point of S and
its isomorphism type is a point of T. No linear ordering of S is assumed.
All sums and quotients here are in Nat. The last division is proved exact.
-/
namespace Dicyclic.Counts

private def total {X : Type} (xs : List X) (f : X → Nat) := (xs.map f).sum

private theorem total_zero {X : Type} (xs : List X) : total xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all [total]

private theorem total_add {X : Type} (xs : List X) (f g : X → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    rw [ih]
    omega

private theorem total_single {X : Type} [DecidableEq X] (xs : List X)
    (h : xs.Nodup) (p : X) (f : X → Nat) :
    total xs (fun x => if p = x then f x else 0) = if p ∈ xs then f p else 0 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    specialize ih hxs
    change (if p = x then f x else 0) + total xs _ = _
    rw [ih]
    by_cases hp : p = x
    · subst p
      simp [hx]
    · simp [hp]

/-- A finite list of all objects, with each object occurring once. -/
structure Domain (X : Type) where
  items : List X
  distinct : items.Nodup
  complete : ∀ x : X, x ∈ items

namespace Domain
variable {X Y : Type}

def sum (A : Domain X) (f : X → Nat) := (A.items.map f).sum

theorem congr (A : Domain X) {f g : X → Nat} (h : ∀ x, f x = g x) :
    A.sum f = A.sum g := by rw [funext h]

theorem add (A : Domain X) (f g : X → Nat) :
    A.sum (fun x => f x + g x) = A.sum f + A.sum g :=
  total_add A.items f g

theorem mulRight (A : Domain X) (f : X → Nat) (k : Nat) :
    A.sum (fun x => f x * k) = A.sum f * k := by
  unfold sum
  induction A.items with
  | nil => simp
  | cons x xs ih => simp [Nat.add_mul, ih]

theorem mulLeft (A : Domain X) (k : Nat) (f : X → Nat) :
    A.sum (fun x => k * f x) = k * A.sum f := by
  simp only [Nat.mul_comm k, mulRight]

theorem swap (A : Domain X) (B : Domain Y) (f : X → Y → Nat) :
    A.sum (fun x => B.sum (f x)) = B.sum (fun y => A.sum (fun x => f x y)) := by
  unfold sum
  induction A.items with
  | nil => simpa only [total, List.map_nil, List.sum_nil] using (total_zero B.items).symm
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (total_add B.items (f x) (fun y => (xs.map (fun z => f z y)).sum)).symm

theorem single [DecidableEq X] (A : Domain X) (p : X) (f : X → Nat) :
    A.sum (fun x => if p = x then f x else 0) = f p :=
  (total_single A.items A.distinct p f).trans (ite_eq_left (A.complete p))

theorem split [DecidableEq Y] (A : Domain X) (B : Domain Y) (t : X → Y) (f : X → Nat) :
    A.sum f = B.sum (fun y => A.sum (fun x => if t x = y then f x else 0)) := by
  rw [swap]
  exact A.congr fun x => (B.single (t x) (fun _ => f x)).symm

/-- Number of selected objects of a specified type. -/
def count [DecidableEq Y] (A : Domain X) (t : X → Y) (p : X → Bool) (y : Y) :=
  A.sum (fun x => if t x = y ∧ p x = true then 1 else 0)

theorem group [DecidableEq Y] (A : Domain X) (B : Domain Y) (t : X → Y) (p : X → Bool)
    (w : Y → Nat) :
    A.sum (fun x => if p x then w (t x) else 0) =
    B.sum (fun y => A.count t p y * w y) := by
  rw [A.split B t]
  apply B.congr
  intro y
  unfold count
  rw [← mulRight]
  apply A.congr
  intro x
  by_cases h : t x = y <;> cases p x <;> simp [h]

end Domain

namespace Domain

open Lean.Grind
variable {X Y Z : Type}

/-- Number of objects. -/
def card (A : Domain X) := A.sum fun _ => 1

theorem const (A : Domain X) (k : Nat) : A.sum (fun _ => k) = A.card * k := by
  simpa only [Nat.one_mul, card] using A.mulRight (fun _ => 1) k

/-- Reindexing a finite sum under a permutation. -/
theorem reindex [DecidableEq X] (A : Domain X) (f g : X → X)
    (lf : ∀ x, g (f x) = x) (rf : ∀ x, f (g x) = x) (w : X → Nat) :
    A.sum (fun x => w (f x)) = A.sum w := by
  rw [A.split A f]
  apply A.congr
  intro y
  refine Eq.trans ?_ (A.single (g y) (fun _ => w y))
  apply A.congr
  intro x
  by_cases h : f x = y
  · rw [← h, lf]
    simp
  · have hx : g y ≠ x := by
      intro e
      rw [← e, rf] at h
      exact h rfl
    simp [h, hx]

variable [IntModule X] [IntModule Y] [DecidableEq X] [DecidableEq Y]

theorem translate (A : Domain X) (w : X → Nat) (a : X) :
    A.sum (fun x => w (x + a)) = A.sum w :=
  A.reindex (fun x => x + a) (fun x => x - a)
    (by intro x; grind) (by intro x; grind) w

/-- Uniform pushforward of a finite group under a surjective additive map.
Average the translated sum in two orders. -/
theorem uniform (A : Domain X) (B : Domain Y) (f : X → Y)
    (additive : ∀ x a, f (x + a) = f x + f a)
    (onto : ∀ y, ∃ a, f a = y) (w : Y → Nat) :
    A.sum (fun x => w (f x)) * B.card = A.card * B.sum w := by
  rw [Nat.mul_comm, ← B.const, ← A.const]
  refine Eq.trans ?_ (Eq.trans (B.swap A (fun y x => w (f x + y))) ?_)
  · apply B.congr
    intro y
    obtain ⟨a, rfl⟩ := onto y
    simpa only [additive] using (A.translate (fun x => w (f x)) a).symm
  · apply A.congr
    intro x
    simpa only [AddCommMonoid.add_comm (f x)] using B.translate w (f x)

/-- For cosets modulo U and V, f projects modulo U+V. The other map g
can even be arbitrary. This proves the difference count without assuming
equal fibers. -/
theorem differences (A : Domain X) (C : Domain Z) (B : Domain Y)
    (f : X → Y) (g : Z → Y)
    (additive : ∀ x a, f (x + a) = f x + f a)
    (onto : ∀ y, ∃ a, f a = y) (w : Y → Nat) :
    A.sum (fun x => C.sum (fun z => w (f x - g z))) * B.card =
    A.card * C.card * B.sum w := by
  rw [A.swap, ← C.mulRight, Nat.mul_comm A.card, Nat.mul_assoc, ← C.const]
  apply C.congr
  intro z
  rw [A.uniform B f additive onto (fun y => w (y - g z))]
  rw [show B.sum (fun y => w (y - g z)) = B.sum w from
    by simpa only [AddCommGroup.sub_eq_add_neg] using B.translate w (-(g z))]

end Domain

/-- The needed properties of a subgroup lattice. The data include a
representative for every realized shape. Homogeneity only requires that
isomorphic subgroups contain the same number of subgroups of each shape. -/
structure Model (S T : Type) [DecidableEq T] where
  points : Domain S
  shapes : Domain T
  tag : S → T
  rep : T → S
  rep_tag : ∀ t, tag (rep t) = t
  below : S → S → Bool
  top : S
  below_top : ∀ x, below x top = true
  refl : ∀ x, below x x = true
  join : S → S → S
  join_le : ∀ u v x, below (join u v) x = true ↔ below u x = true ∧ below v x = true
  order : T → Nat
  strict : ∀ x y, below x y = true → x ≠ y → order (tag x) < order (tag y)
  homogeneous : ∀ x y, tag x = tag y → ∀ t,
    points.count tag (fun u => below u x) t = points.count tag (fun u => below u y) t
  index : T → Nat
  positive : ∀ t, 0 < index t
  divides : ∀ x y, below x y = true → index (tag y) ∣ index (tag x)

namespace Model
variable {S T : Type} [DecidableEq T] (M : Model S T)

/-- Number of type b subgroups in a group of type a. -/
def n (a b : T) := M.points.count M.tag (fun u => M.below u (M.rep a)) b

/-- Weight of a lattice point, including the choice of a coset. -/
def wt (u : S) := M.index (M.tag u)

theorem collect (d : S) (w : T → Nat) :
    M.points.sum (fun u => if M.below u d then w (M.tag u) else 0) =
    M.shapes.sum (fun t => M.n (M.tag d) t * w t) := by
  rw [M.points.group M.shapes M.tag (fun u => M.below u d) w]
  apply M.shapes.congr
  intro t
  rw [M.homogeneous d (M.rep (M.tag d)) (M.rep_tag _).symm t]
  rfl

theorem collect_top (w : T → Nat) :
    M.points.sum (fun u => w (M.tag u)) =
    M.shapes.sum (fun t => M.n (M.tag M.top) t * w t) := by
  simpa only [M.below_top, ite_true] using M.collect M.top w

/-- The number of external subgroups in the coset parametrization. -/
theorem external_count :
    M.points.sum M.wt = M.shapes.sum (fun t => M.n (M.tag M.top) t * M.index t) :=
  M.collect_top M.index

variable [DecidableEq S]

/-- Sum over ordered pairs with specified join, prior to collecting by type. -/
def fiber (f : S → S → Nat) (d : S) :=
  M.points.sum fun u => M.points.sum fun v => if M.join u v = d then f u v else 0

def mass (d : S) := M.fiber (fun u v => M.wt u * M.wt v) d

def F (t : T) := M.mass (M.rep t)

theorem regroup (f : S → S → Nat) (g : S → Nat) :
    M.points.sum (fun d => M.fiber f d * g d) =
    M.points.sum (fun u => M.points.sum (fun v => f u v * g (M.join u v))) := by
  unfold fiber
  simp only [← Domain.mulRight]
  rw [Domain.swap]
  apply M.points.congr
  intro u
  rw [Domain.swap]
  apply M.points.congr
  intro v
  have h := M.points.single (M.join u v) (fun d => f u v * g d)
  refine Eq.trans ?_ h
  apply M.points.congr
  intro d
  by_cases e : M.join u v = d <;> simp [e]


/-- The cumulative join mass on a principal ideal factors as a square. -/
theorem cumulative (d : S) :
    M.points.sum (fun x => if M.below x d then M.mass x else 0) =
    (M.shapes.sum fun t => M.n (M.tag d) t * M.index t) ^ 2 := by
  have h := M.regroup (fun u v => M.wt u * M.wt v)
    (fun x => if M.below x d then 1 else 0)
  rw [← M.collect d M.index, Nat.pow_two]
  refine Eq.trans ?_ (Eq.trans h ?_)
  · apply M.points.congr
    intro x
    cases M.below x d <;> simp [mass]
  · rw [← Domain.mulRight]
    apply M.points.congr
    intro u
    rw [← Domain.mulLeft]
    apply M.points.congr
    intro v
    by_cases hu : M.below u d = true <;> by_cases hv : M.below v d = true <;>
      simp [M.join_le, hu, hv, wt]

def properSum (t : T) :=
  M.shapes.sum (fun b => M.n t b * (if M.order b < M.order t then M.F b else 0))

def allPairs (t : T) :=
  (M.shapes.sum fun b => M.n t b * M.index b) ^ 2

private theorem peel (d : S)
    (ih : ∀ x, M.order (M.tag x) < M.order (M.tag d) → M.mass x = M.F (M.tag x)) :
    M.mass d + M.properSum (M.tag d) = M.allPairs (M.tag d) := by
  have h : M.points.sum (fun x => if M.below x d then M.mass x else 0) =
      M.mass d + M.properSum (M.tag d) := by
    unfold properSum
    rw [← M.collect d (fun t => if M.order t < M.order (M.tag d) then M.F t else 0)]
    conv => rhs; lhs; rw [← M.points.single d M.mass]
    rw [← Domain.add]
    apply M.points.congr
    intro x
    by_cases hxd : x = d
    · subst x
      simp [M.refl]
    · by_cases hle : M.below x d = true
      · have hlt := M.strict x d hle hxd
        simp [Ne.symm hxd, hle, hlt, ih x hlt]
      · simp [Ne.symm hxd, hle]
  exact h.symm.trans (M.cumulative d)

/-- The join mass is constant on each isomorphism type, even when
quotient types of two embeddings differ. -/
theorem mass_by_type (d : S) : M.mass d = M.F (M.tag d) := by
  suffices ∀ k x, M.order (M.tag x) = k → M.mass x = M.F (M.tag x) from this _ d rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x hx
    have low : ∀ y, M.order (M.tag y) < k → M.mass y = M.F (M.tag y) :=
      fun y hy => ih _ hy y rfl
    have hx' := M.peel x (hx.symm ▸ low)
    have hr : M.order (M.tag (M.rep (M.tag x))) = k := by rw [M.rep_tag, hx]
    have hr' := M.peel (M.rep (M.tag x)) (hr.symm ▸ low)
    rw [M.rep_tag] at hr'
    exact Nat.add_right_cancel (hx'.trans hr'.symm)

/-- The subtraction in the type recurrence is never truncated. -/
theorem mass_identity (t : T) : M.F t + M.properSum t = M.allPairs t := by
  have h := M.peel (M.rep t) (fun x _ => M.mass_by_type x)
  rw [M.rep_tag] at h
  exact h

theorem mass_recurrence (t : T) :
    M.F t = (M.shapes.sum fun b => M.n t b * M.index b) ^ 2 -
      M.shapes.sum (fun b => M.n t b * (if M.order b < M.order t then M.F b else 0)) := by
  change M.F t = M.allPairs t - M.properSum t
  rw [← M.mass_identity, Nat.add_sub_cancel]

omit [DecidableEq S] in
theorem top_count (t : T) :
    M.points.sum (fun d => if M.tag d = t then 1 else 0) = M.n (M.tag M.top) t := by
  unfold n
  rw [← M.homogeneous M.top (M.rep (M.tag M.top)) (M.rep_tag _).symm t]
  simp [Domain.count, M.below_top]

/-- Number of overgroups of d of relative index two. -/
def above (d : S) :=
  M.points.sum fun e =>
    if M.below d e = true ∧ M.order (M.tag e) = 2 * M.order (M.tag d) then 1 else 0

omit [DecidableEq S] in
/-- Count incidences with a lower point of type t, first by the lower
point and then by the upper point. Only the latter count needs uniformity. -/
theorem chains (t : T) :
    M.points.sum (fun d => if M.tag d = t then M.above d else 0) =
    M.shapes.sum (fun b => M.n (M.tag M.top) b *
      (if M.order b = 2 * M.order t then M.n b t else 0)) := by
  let g := fun b => if M.order b = 2 * M.order t then M.n b t else 0
  rw [← M.collect_top g]
  let inc := fun d e =>
    if M.tag d = t ∧ M.below d e = true ∧ M.order (M.tag e) = 2 * M.order t then 1 else 0
  refine Eq.trans ?_ (Eq.trans (M.points.swap M.points inc) ?_)
  · apply M.points.congr
    intro d
    by_cases h : M.tag d = t
    · simp [inc, above, h]
    · simp only [inc, h, false_and, ite_false]
      exact (total_zero M.points.items).symm
  · apply M.points.congr
    intro e
    unfold g n
    rw [← M.homogeneous e (M.rep (M.tag e)) (M.rep_tag _).symm t]
    by_cases h : M.order (M.tag e) = 2 * M.order t
    · simp [inc, h, Domain.count]
    · simp only [inc, h, and_false, ite_false]
      exact total_zero M.points.items

def chainFactor (t : T) :=
  M.n (M.tag M.top) t + M.shapes.sum (fun b => M.n (M.tag M.top) b *
    (if M.order b = 2 * M.order t then M.n b t else 0))

omit [DecidableEq S] in
theorem chain_factor (t : T) :
    M.points.sum (fun d => if M.tag d = t then 1 + M.above d else 0) =
    M.chainFactor t := by
  unfold chainFactor
  rw [← M.top_count, ← M.chains, ← Domain.add]
  apply M.points.congr
  intro d
  by_cases h : M.tag d = t <;> simp [h]

omit [DecidableEq S] in
theorem weighted_chains (w : T → Nat) :
    M.points.sum (fun d => w (M.tag d) * (1 + M.above d)) =
    M.shapes.sum (fun t => w t * M.chainFactor t) := by
  rw [M.points.split M.shapes M.tag]
  apply M.shapes.congr
  intro t
  rw [← M.chain_factor, ← Domain.mulLeft]
  apply M.points.congr
  intro d
  by_cases h : M.tag d = t <;> simp [h]

/-- Size of each fiber of the difference map on the two coset spaces. -/
def scale (u v : S) := M.wt u * M.wt v / M.wt (M.join u v)

omit [DecidableEq S] in
theorem scale_exact (u v : S) :
    M.scale u v * M.wt (M.join u v) = M.wt u * M.wt v := by
  have h := ((M.join_le u v _).mp (M.refl _)).1
  exact Nat.div_mul_cancel (Nat.dvd_mul_right_of_dvd (M.divides _ _ h) _)

theorem fiber_scale (d : S) :
    M.fiber M.scale d * M.wt d = M.mass d := by
  unfold mass fiber
  rw [← Domain.mulRight]
  apply M.points.congr
  intro u
  rw [← Domain.mulRight]
  apply M.points.congr
  intro v
  by_cases h : M.join u v = d
  · subst d
    simpa only [ite_true] using M.scale_exact u v
  · simp [h]

theorem exact_divisor (t : T) : M.index t ∣ M.F t := by
  refine ⟨M.fiber M.scale (M.rep t), ?_⟩
  have h := M.fiber_scale (M.rep t)
  unfold wt at h
  rw [M.rep_tag, Nat.mul_comm] at h
  exact h.symm

theorem scale_by_type (d : S) :
    M.fiber M.scale d = M.F (M.tag d) / M.index (M.tag d) := by
  rw [← M.mass_by_type d, ← M.fiber_scale d, Nat.mul_comm]
  exact (Nat.mul_div_cancel_left _ (M.positive _)).symm

/-- The type-only sum of the numbers of successful external pairs.
The hypothesis expresses the difference-map count before grouping.
No hypothesis that an individual overgroup count is type-invariant is used. -/
theorem external_pairs (ok : S → S → Nat)
    (diff : ∀ u v, ok u v * M.wt (M.join u v) =
      M.wt u * M.wt v * (1 + M.above (M.join u v))) :
    M.points.sum (fun u => M.points.sum (ok u)) =
    M.shapes.sum (fun t => M.F t / M.index t * M.chainFactor t) := by
  rw [← M.weighted_chains (fun t => M.F t / M.index t)]
  simp only [← M.scale_by_type]
  rw [M.regroup M.scale (fun d => 1 + M.above d)]
  apply M.points.congr
  intro u
  apply M.points.congr
  intro v
  apply Nat.eq_of_mul_eq_mul_right (M.positive (M.tag (M.join u v)))
  change ok u v * M.wt (M.join u v) = _ * M.wt (M.join u v)
  rw [diff, Nat.mul_right_comm (M.scale u v), M.scale_exact]


end Model

/-- A relation defining a bijection of two selected subsets permits
counting on either side, without an arbitrary choice of representatives. -/
theorem matching {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (A : Domain X) (B : Domain Y) (p : X → Prop) (q : Y → Prop)
    [DecidablePred p] [DecidablePred q]
    (rel : X → Y → Prop) [∀ x y, Decidable (rel x y)]
    (range : ∀ x y, rel x y → p x ∧ q y)
    (left : ∀ x, p x → ∃ y, ∀ z, rel x z ↔ y = z)
    (right : ∀ y, q y → ∃ x, ∀ v, rel v y ↔ x = v) :
    A.sum (fun x => if p x then 1 else 0) = B.sum (fun y => if q y then 1 else 0) := by
  refine Eq.trans ?_ (Eq.trans (A.swap B (fun x y => if rel x y then 1 else 0)) ?_)
  · apply A.congr
    intro x
    by_cases hx : p x
    · obtain ⟨y, hy⟩ := left x hx
      simp only [hy, hx, ite_true]
      exact (B.single y (fun _ => 1)).symm
    · have h : ∀ y, ¬rel x y := fun y hxy => hx (range x y hxy).1
      simp only [hx, h, ite_false]
      exact (total_zero B.items).symm
  · apply B.congr
    intro y
    by_cases hy : q y
    · obtain ⟨x, hx⟩ := right y hy
      simp only [hx, hy, ite_true]
      exact A.single x (fun _ => 1)
    · have h : ∀ x, ¬rel x y := fun x hxy => hy (range x y hxy).2
      simp only [hy, h, ite_false]
      exact total_zero A.items

namespace Model
open Lean.Grind
variable {S T : Type} [DecidableEq T] (M : Model S T) (Q : S → Type)
    [∀ d, IntModule (Q d)] [∀ d, DecidableEq (Q d)]

def doubleZero {X : Type} [IntModule X] [DecidableEq X] (x : X) : Nat :=
  if x + x = 0 then 1 else 0

def invElt {X : Type} [IntModule X] (x : X) : Prop := x + x = 0 ∧ x ≠ 0

def covers (d e : S) : Prop :=
  M.below d e = true ∧ M.order (M.tag e) = 2 * M.order (M.tag d)

instance {X : Type} [IntModule X] [DecidableEq X] (x : X) : Decidable (invElt x) := by
  unfold invElt
  infer_instance

instance (d e : S) : Decidable (M.covers d e) := by
  unfold covers
  infer_instance

/-- Quotient domains and the incidence relation between nonzero involutions
of a quotient and its relative index-two overgroups. The two projection
maps take a pair of cosets to the quotient at their join. -/
structure Quotients where
  space : ∀ d, Domain (Q d)
  cardinality : ∀ d, (space d).card = M.wt d
  project : ∀ u d, M.below u d = true → Q u → Q d
  additive : ∀ u d h x y, project u d h (x + y) = project u d h x + project u d h y
  onto : ∀ u d h t, ∃ x, project u d h x = t
  link : ∀ d, Q d → S → Prop
  link_dec : ∀ d x e, Decidable (link d x e)
  link_range : ∀ d x e, link d x e → invElt x ∧ M.covers d e
  link_up : ∀ d x, invElt x → ∃ e, ∀ f, link d x f ↔ e = f
  link_down : ∀ d e, M.covers d e → ∃ x, ∀ y, link d y e ↔ x = y

variable {M Q} (L : M.Quotients Q)

def Quotients.good (u v : S) : Nat :=
  (L.space u).sum fun x => (L.space v).sum fun y => doubleZero
    (L.project u (M.join u v) ((M.join_le _ _ _).mp (M.refl _)).1 x -
     L.project v (M.join u v) ((M.join_le _ _ _).mp (M.refl _)).2 y)

variable [DecidableEq S]

theorem Quotients.involutions (d : S) :
    (L.space d).sum doubleZero = 1 + M.above d := by
  letI := L.link_dec d
  have h := matching (L.space d) M.points invElt (M.covers d)
    (L.link d) (L.link_range d) (L.link_up d) (L.link_down d)
  change _ = 1 + M.points.sum (fun e => if M.covers d e then 1 else 0)
  rw [← h]
  have hz := (L.space d).single 0 (fun _ => 1)
  refine Eq.trans ?_ (congrArg (fun k => k + _) hz)
  rw [← Domain.add]
  apply Domain.congr
  intro x
  by_cases hx : x = 0
  · subst x
    simp [doubleZero, invElt, AddCommMonoid.zero_add]
  · simp [Ne.symm hx, doubleZero, invElt, hx]

theorem Quotients.success_at (u v : S) :
    L.good u v * M.wt (M.join u v) =
      M.wt u * M.wt v * (1 + M.above (M.join u v)) := by
  have h := (M.join_le u v _).mp (M.refl _)
  have g := (L.space u).differences (L.space v) (L.space (M.join u v))
    (L.project u _ h.1) (L.project v _ h.2)
    (L.additive u _ h.1) (L.onto u _ h.1) doubleZero
  rw [L.cardinality, L.cardinality, L.cardinality, L.involutions] at g
  exact g

/-- The external-pair type formula from the double-zero difference test.
The quotient data record no pair counts and no probabilities. -/
theorem Quotients.success :
    M.points.sum (fun u => M.points.sum (L.good u)) =
      M.shapes.sum (fun t => M.F t / M.index t * M.chainFactor t) :=
  M.external_pairs L.good L.success_at

end Model
end Dicyclic.Counts

end
section -- Groups

/-!
The inversion extension of an additive abelian group with a distinguished
square z.  IntModule is Lean's bundled additive abelian group with integer
multiples.  None of the structural results require finiteness.
-/
namespace Dicyclic.Inversion

open Lean.Grind

variable {A : Type} [IntModule A]

/-- The second coordinate records membership in the outside coset. -/
def mul (z : A) : A × Bool → A × Bool → A × Bool
  | (a, false), (b, i) => (a + b, i)
  | (a, true), (b, false) => (a - b, true)
  | (a, true), (b, true) => (a - b + z, false)

def inv (z : A) : A × Bool → A × Bool
  | (a, false) => (-a, false)
  | (a, true) => (a + z, true)

variable {z : A}

theorem mul_assoc (hz : z + z = 0) (g h k : A × Bool) :
    mul z (mul z g h) k = mul z g (mul z h k) := by
  rcases g with ⟨a, _ | _⟩ <;> rcases h with ⟨b, _ | _⟩ <;>
    rcases k with ⟨c, _ | _⟩ <;> simp [mul] <;> grind

theorem one_mul (z : A) (g : A × Bool) : mul z (0, false) g = g := by
  rcases g with ⟨a, i⟩
  simp [mul, AddCommMonoid.zero_add]

theorem mul_one (z : A) (g : A × Bool) : mul z g (0, false) = g := by
  rcases g with ⟨a, _ | _⟩ <;> simp [mul] <;> grind

theorem inv_mul (hz : z + z = 0) (g : A × Bool) :
    mul z (inv z g) g = (0, false) := by
  rcases g with ⟨a, _ | _⟩ <;> simp [mul, inv] <;> grind

theorem mul_inv (z : A) (g : A × Bool) :
    mul z g (inv z g) = (0, false) := by
  rcases g with ⟨a, _ | _⟩ <;> simp [mul, inv] <;> grind

theorem square (z a : A) : mul z (a, true) (a, true) = (z, false) := by
  simp [mul, AddCommGroup.sub_self, AddCommMonoid.zero_add]

theorem inverts (z a x : A) :
    mul z (mul z (x, true) (a, false)) (inv z (x, true)) = (-a, false) := by
  simp [mul, inv]
  grind

/-- Subgroups are predicates closed under the displayed group operations. -/
structure Sub (z : A) (H : A × Bool → Prop) : Prop where
  one : H (0, false)
  mul_mem : ∀ {a b}, H a → H b → H (mul z a b)
  inv_mem : ∀ {a}, H a → H (inv z a)

structure Base (U : A → Prop) : Prop where
  zero : U 0
  plus : ∀ {a b}, U a → U b → U (a + b)
  neg : ∀ {a}, U a → U (-a)

variable {U V : A → Prop} {H K : A × Bool → Prop} {x y : A}

theorem Base.minus (hU : Base U) {a b} (ha : U a) (hb : U b) : U (a - b) := by
  rw [AddCommGroup.sub_eq_add_neg]
  exact hU.plus ha (hU.neg hb)

def trace (H : A × Bool → Prop) (a : A) : Prop := H (a, false)

def inner (U : A → Prop) : A × Bool → Prop
  | (a, false) => U a
  | (_, true) => False

/-- The base part U and the outside coset x + U. -/
def outer (U : A → Prop) (x : A) : A × Bool → Prop
  | (a, false) => U a
  | (a, true) => U (a - x)

theorem Sub.base (hH : Sub z H) : Base (trace H) where
  zero := hH.one
  plus := fun {a b} ha hb => hH.mul_mem (a := (a, false)) (b := (b, false)) ha hb
  neg := fun {a} ha => hH.inv_mem (a := (a, false)) ha

theorem inner_sub (z : A) (hU : Base U) : Sub z (inner U) where
  one := hU.zero
  mul_mem := by
    rintro ⟨a, _ | _⟩ ⟨b, _ | _⟩ ha hb <;> simp [inner] at ha hb
    exact hU.plus ha hb
  inv_mem := by
    rintro ⟨a, _ | _⟩ ha <;> simp [inner] at ha
    exact hU.neg ha

theorem outer_self (hU : Base U) (x : A) : outer U x (x, true) := by
  simp [outer, AddCommGroup.sub_self, hU.zero]

theorem outer_sub (hU : Base U) (uz : U z) (x : A) : Sub z (outer U x) where
  one := hU.zero
  mul_mem := by
    rintro ⟨a, _ | _⟩ ⟨b, _ | _⟩ ha hb <;> simp only [outer, mul] at *
    · exact hU.plus ha hb
    · rw [show a + b - x = a + (b - x) by grind]
      exact hU.plus ha hb
    · rw [show a - b - x = (a - x) - b by grind]
      exact hU.minus ha hb
    · rw [show a - b + z = (a - x) - (b - x) + z by grind]
      exact hU.plus (hU.minus ha hb) uz
  inv_mem := by
    rintro ⟨a, _ | _⟩ ha <;> simp only [outer, inv] at *
    · exact hU.neg ha
    · rw [show a + z - x = (a - x) + z by grind]
      exact hU.plus ha uz

theorem Sub.square_mem (hH : Sub z H) (hx : H (x, true)) : trace H z := by
  have h := hH.mul_mem hx hx
  rw [square] at h
  exact h

theorem Sub.outer_eq (hH : Sub z H) (hx : H (x, true)) :
    H = outer (trace H) x := by
  funext g
  rcases g with ⟨a, _ | _⟩
  · rfl
  · apply propext
    change H (a, true) ↔ H (a - x, false)
    constructor
    · intro ha
      have h := hH.mul_mem ha (hH.inv_mem hx)
      simp only [inv, mul, show a - (x + z) + z = a - x by grind] at h
      exact h
    · intro ha
      have h := hH.mul_mem ha hx
      simp only [mul, AddCommGroup.sub_add_cancel] at h
      exact h

omit [IntModule A] in
theorem Sub.inner_eq (no : ∀ a, ¬H (a, true)) :
    H = inner (trace H) := by
  funext g
  rcases g with ⟨a, _ | _⟩
  · rfl
  · exact propext (iff_false_intro (no a))

theorem subgroup_iff (z : A) (H : A × Bool → Prop) :
    Sub z H ↔ (∃ U, Base U ∧ H = inner U) ∨
      (∃ U x, Base U ∧ U z ∧ H = outer U x) := by
  constructor
  · intro hH
    by_cases h : ∃ x, H (x, true)
    · obtain ⟨x, hx⟩ := h
      exact .inr ⟨trace H, x, hH.base, hH.square_mem hx, hH.outer_eq hx⟩
    · exact .inl ⟨trace H, hH.base, Sub.inner_eq (fun a ha => h ⟨a, ha⟩)⟩
  · rintro (⟨U, hU, rfl⟩ | ⟨U, x, hU, uz, rfl⟩)
    · exact inner_sub z hU
    · exact outer_sub hU uz x

theorem outer_eq_iff (hU : Base U) (x y : A) :
    outer U x = outer V y ↔ U = V ∧ U (x - y) := by
  constructor
  · intro he
    have huv : U = V := funext fun a => congrFun he (a, false)
    subst V
    have hx := outer_self hU x
    rw [he] at hx
    exact ⟨rfl, hx⟩
  · rintro ⟨rfl, hxy⟩
    funext g
    rcases g with ⟨a, _ | _⟩
    · rfl
    · apply propext
      change U (a - x) ↔ U (a - y)
      constructor
      · intro ha
        rw [show a - y = (a - x) + (x - y) by grind]
        exact hU.plus ha hxy
      · intro ha
        rw [show a - x = (a - y) - (x - y) by grind]
        exact hU.minus ha hxy

theorem inner_ne_outer (hV : Base V) (y : A) : inner U ≠ outer V y := by
  intro he
  have hy := outer_self hV y
  rw [← he] at hy
  exact hy

/-- Membership in the setwise product, without assuming it is a subgroup. -/
def SetProd (z : A) (H K : A × Bool → Prop) (g : A × Bool) : Prop :=
  ∃ a b, H a ∧ K b ∧ mul z a b = g

def Permutes (z : A) (H K : A × Bool → Prop) : Prop :=
  ∀ g, SetProd z H K g ↔ SetProd z K H g

theorem Permutes.symm (hp : Permutes z H K) : Permutes z K H :=
  fun g => (hp g).symm

/-- The base subgroups commute setwise even with an arbitrary subset. -/
theorem inner_permutes (z : A) (hU : Base U) (K : A × Bool → Prop) :
    Permutes z (inner U) K := by
  intro g
  constructor
  · rintro ⟨⟨a, i⟩, ⟨b, j⟩, ha, hb, rfl⟩
    cases i
    · change U a at ha
      cases j
      · exact ⟨(b, false), (a, false), hb, ha, by simp [mul, AddCommMonoid.add_comm]⟩
      · exact ⟨(b, true), (-a, false), hb, hU.neg ha, by simp [mul]; grind⟩
    · exact False.elim ha
  · rintro ⟨⟨b, j⟩, ⟨a, i⟩, hb, ha, rfl⟩
    cases i
    · change U a at ha
      cases j
      · exact ⟨(a, false), (b, false), ha, hb, by simp [mul, AddCommMonoid.add_comm]⟩
      · exact ⟨(-a, false), (b, true), hU.neg ha, hb, by simp [mul]; grind⟩
    · exact False.elim ha

/-- Membership in U + V. -/
def SumMem (U V : A → Prop) (d : A) : Prop :=
  ∃ u v, U u ∧ V v ∧ u + v = d

theorem SumMem.swap_neg (hU : Base U) (hV : Base V)
    (hd : SumMem U V (x - y + (x - y))) : SumMem V U (y - x + (y - x)) := by
  obtain ⟨u, v, hu, hv, he⟩ := hd
  exact ⟨-v, -u, hV.neg hv, hU.neg hu, by grind⟩

/-- Reorder an individual product by moving its discrepancy into the base. -/
theorem reverse_product (z : A) (hU : Base U) (hV : Base V)
    (hd : SumMem U V (x - y + (x - y))) {g : A × Bool}
    (hg : SetProd z (outer U x) (outer V y) g) :
    SetProd z (outer V y) (outer U x) g := by
  obtain ⟨u, v, hu, hv, he⟩ := hd
  obtain ⟨⟨a, i⟩, ⟨b, j⟩, ha, hb, rfl⟩ := hg
  cases i <;> cases j <;> simp only [outer] at ha hb
  · exact ⟨(b, false), (a, false), hb, ha, by simp [mul, AddCommMonoid.add_comm]⟩
  · exact ⟨(b, true), (-a, false), hb, hU.neg ha, by simp [mul]; grind⟩
  · exact ⟨(-b, false), (a, true), hV.neg hb, ha, by simp [mul]; grind⟩
  · refine ⟨(v - (b - y) + y, true), (-(a - x) - u + x, true), ?_, ?_, ?_⟩
    · simp only [outer, AddCommGroup.add_sub_cancel]
      exact hV.minus hv hb
    · simp only [outer, AddCommGroup.add_sub_cancel]
      exact hU.minus (hU.neg ha) hu
    · simp [mul]
      grind

/-- Necessity already follows by trying to reverse one pair of representatives. -/
theorem double_mem (hU : Base U) (hV : Base V) (uz : U z)
    (hp : Permutes z (outer U x) (outer V y)) :
    SumMem U V (x - y + (x - y)) := by
  have hg : SetProd z (outer U x) (outer V y) (x - y + z, false) :=
    ⟨(x, true), (y, true), outer_self hU x, outer_self hV y, rfl⟩
  obtain ⟨⟨b, i⟩, ⟨a, j⟩, hb, ha, he⟩ := (hp _).mp hg
  cases i <;> cases j <;> simp [outer, mul] at hb ha he
  · exact ⟨a - z + (a - z), b + b, hU.plus (hU.minus ha uz) (hU.minus ha uz),
      hV.plus hb hb, by grind⟩
  · exact ⟨-(a - x), b - y, hU.neg ha, hb, by grind⟩

/-- For two outside subgroups the condition is exactly 2(x-y) ∈ U+V.
The forward implication only needs the square to belong to U. -/
theorem outer_permutes_iff (hU : Base U) (hV : Base V) (uz : U z) (x y : A) :
    Permutes z (outer U x) (outer V y) ↔ SumMem U V (x - y + (x - y)) := by
  refine ⟨double_mem hU hV uz, ?_⟩
  intro hd g
  exact ⟨reverse_product z hU hV hd, reverse_product z hV hU (hd.swap_neg hU hV)⟩

/-- The subgroup generated by a single element, by the intersection definition. -/
def generated (z : A) (g w : A × Bool) : Prop :=
  ∀ L, Sub z L → L g → L w

def Cyclic (z : A) (H : A × Bool → Prop) : Prop :=
  ∃ g, H = generated z g

theorem generated_sub (z : A) (g : A × Bool) : Sub z (generated z g) where
  one := fun _ h _ => h.one
  mul_mem := fun ha hb L h hLg => h.mul_mem (ha L h hLg) (hb L h hLg)
  inv_mem := fun ha L h hLg => h.inv_mem (ha L h hLg)

theorem generated_self (z : A) (g : A × Bool) : generated z g g :=
  fun _ _ h => h

/-- The base part of every cyclic subgroup meeting the outside coset. -/
def squareSpan (z a : A) : Prop := a = 0 ∨ a = z

theorem squareSpan_base (hz : z + z = 0) : Base (squareSpan z) where
  zero := .inl rfl
  plus := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> unfold squareSpan <;> grind
  neg := by
    rintro a (rfl | rfl) <;> unfold squareSpan <;> grind

theorem generated_outer (hz : z + z = 0) (x : A) :
    generated z (x, true) = outer (squareSpan z) x := by
  have hZ := squareSpan_base hz
  have hG := generated_sub z (x, true)
  have hx := generated_self z (x, true)
  have hT : trace (generated z (x, true)) = squareSpan z := by
    funext a
    apply propext
    constructor
    · intro ha
      exact ha _ (outer_sub hZ (.inr rfl) x) (outer_self hZ x)
    · rintro (rfl | rfl)
      · exact hG.one
      · exact hG.square_mem hx
  exact (hG.outer_eq hx).trans (congrArg (fun U => outer U x) hT)

theorem generated_inner_no_outer (z a x : A) : ¬ generated z (a, false) (x, true) := by
  have hAll : Base (fun _ : A => True) := ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩
  intro h
  exact h _ (inner_sub z hAll) trivial

/-- No generator from the base can produce an outside subgroup. -/
theorem outer_cyclic_iff (hz : z + z = 0) (hU : Base U) (x : A) :
    Cyclic z (outer U x) ↔ U = squareSpan z := by
  constructor
  · rintro ⟨⟨a, _ | _⟩, he⟩
    · have hx := outer_self hU x
      rw [he] at hx
      exact (generated_inner_no_outer z a x hx).elim
    · rw [generated_outer hz] at he
      exact ((outer_eq_iff hU x a).mp he).1
  · rintro rfl
    exact ⟨(x, true), (generated_outer hz x).symm⟩

theorem generated_outer_eq_iff (hz : z + z = 0) (x y : A) :
    generated z (x, true) = generated z (y, true) ↔ x - y = 0 ∨ x - y = z := by
  rw [generated_outer hz, generated_outer hz, outer_eq_iff (squareSpan_base hz)]
  exact and_iff_right rfl

theorem cyclic_outer_permutes_iff (hz : z + z = 0) (x y : A) :
    Permutes z (generated z (x, true)) (generated z (y, true)) ↔
      x - y + (x - y) = 0 ∨ x - y + (x - y) = z := by
  have hZ := squareSpan_base hz
  rw [generated_outer hz, generated_outer hz, outer_permutes_iff hZ hZ (.inr rfl)]
  constructor
  · rintro ⟨u, v, hu, hv, he⟩
    rw [← he]
    exact hZ.plus hu hv
  · intro h
    exact ⟨_, 0, h, hZ.zero, AddCommMonoid.add_zero _⟩

/-- Any presentation of the quotient B = A / ⟨z⟩ by a surjection with
the specified kernel. This allows a concrete coordinate model for B. -/
structure Projection (z : A) (B : Type) [IntModule B] where
  map : A → B
  surj : ∀ b, ∃ a, map a = b
  plus : ∀ a a', map (a + a') = map a + map a'
  kernel : ∀ a, map a = 0 ↔ squareSpan z a

namespace Projection

variable {B : Type} [IntModule B] (p : Projection z B)
variable {S T : B → Prop}

theorem map_zero : p.map 0 = 0 := (p.kernel 0).mpr (.inl rfl)
theorem map_z : p.map z = 0 := (p.kernel z).mpr (.inr rfl)

theorem map_neg (a : A) : p.map (-a) = -p.map a := by
  have h := p.plus (-a) a
  rw [AddCommGroup.neg_add_cancel, p.map_zero] at h
  grind

theorem map_minus (a a' : A) : p.map (a - a') = p.map a - p.map a' := by
  rw [AddCommGroup.sub_eq_add_neg, p.plus, p.map_neg, AddCommGroup.sub_eq_add_neg]

def pre (S : B → Prop) (a : A) : Prop := S (p.map a)
def image (U : A → Prop) (b : B) : Prop := ∃ a, U a ∧ p.map a = b

theorem pre_base (hS : Base S) : Base (p.pre S) where
  zero := by simp only [pre, p.map_zero, hS.zero]
  plus := by
    intro a b ha hb
    unfold pre
    rw [p.plus]
    exact hS.plus ha hb
  neg := by
    intro a ha
    unfold pre
    rw [p.map_neg]
    exact hS.neg ha

theorem pre_z (hS : Base S) : p.pre S z := by
  simp only [pre, p.map_z, hS.zero]

theorem image_base (hU : Base U) : Base (p.image U) where
  zero := ⟨0, hU.zero, p.map_zero⟩
  plus := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, hU.plus ha hb, p.plus a b⟩
  neg := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, hU.neg ha, p.map_neg a⟩

theorem pre_image (hU : Base U) (uz : U z) : p.pre (p.image U) = U := by
  funext a
  apply propext
  constructor
  · rintro ⟨b, hb, h⟩
    have hk : squareSpan z (a - b) := (p.kernel _).mp (by
      rw [p.map_minus, h, AddCommGroup.sub_self])
    have hu : U (a - b) := by
      rcases hk with h0 | hz
      · rw [h0]
        exact hU.zero
      · rw [hz]
        exact uz
    simpa only [AddCommGroup.sub_add_cancel] using hU.plus hu hb
  · intro ha
    exact ⟨a, ha, rfl⟩

theorem image_pre (S : B → Prop) : p.image (p.pre S) = S := by
  funext b
  apply propext
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hb
    obtain ⟨a, rfl⟩ := p.surj b
    exact ⟨a, hb, rfl⟩

/-- A quotient subgroup S and a coset representative b determine an outside
subgroup of the original group. -/
def label (S : B → Prop) (b : B) : A × Bool → Prop
  | (a, false) => S (p.map a)
  | (a, true) => S (p.map a - b)

theorem label_map (S : B → Prop) (x : A) :
    p.label S (p.map x) = outer (p.pre S) x := by
  funext g
  rcases g with ⟨a, _ | _⟩
  · rfl
  · simp only [label, outer, pre, p.map_minus]

theorem outside_iff (H : A × Bool → Prop) :
    (Sub z H ∧ ∃ a, H (a, true)) ↔ (∃ S b, Base S ∧ H = p.label S b) := by
  constructor
  · rintro ⟨hH, x, hx⟩
    refine ⟨p.image (trace H), p.map x, p.image_base hH.base, ?_⟩
    rw [p.label_map, p.pre_image hH.base (hH.square_mem hx)]
    exact hH.outer_eq hx
  · rintro ⟨S, b, hS, rfl⟩
    obtain ⟨x, rfl⟩ := p.surj b
    rw [p.label_map]
    exact ⟨outer_sub (p.pre_base hS) (p.pre_z hS) x, x, outer_self (p.pre_base hS) x⟩

theorem label_eq_iff (hS : Base S) (b c : B) :
    p.label S b = p.label T c ↔ S = T ∧ S (b - c) := by
  obtain ⟨x, rfl⟩ := p.surj b
  obtain ⟨y, rfl⟩ := p.surj c
  rw [p.label_map, p.label_map, outer_eq_iff (p.pre_base hS)]
  have h : p.pre S = p.pre T ↔ S = T := by
    constructor
    · intro he
      simpa only [p.image_pre] using congrArg p.image he
    · exact congrArg p.pre
  rw [h]
  simp only [pre, p.map_minus]

theorem sum_mem_iff (T : B → Prop) (a : A) :
    SumMem (p.pre S) (p.pre T) a ↔ SumMem S T (p.map a) := by
  constructor
  · rintro ⟨x, y, hx, hy, rfl⟩
    exact ⟨p.map x, p.map y, hx, hy, (p.plus x y).symm⟩
  · rintro ⟨b, c, hb, hc, he⟩
    obtain ⟨x, rfl⟩ := p.surj b
    refine ⟨x, a - x, hb, ?_, by grind⟩
    unfold pre
    rw [p.map_minus, ← he, show p.map x + c - p.map x = c by grind]
    exact hc

theorem label_permutes_iff (hS : Base S) (hT : Base T) (b c : B) :
    Permutes z (p.label S b) (p.label T c) ↔ SumMem S T (b - c + (b - c)) := by
  obtain ⟨x, rfl⟩ := p.surj b
  obtain ⟨y, rfl⟩ := p.surj c
  rw [p.label_map, p.label_map, outer_permutes_iff (p.pre_base hS) (p.pre_base hT) (p.pre_z hS),
    p.sum_mem_iff T, p.plus, p.map_minus]

def point (b : B) : A × Bool → Prop := p.label (fun t => t = 0) b

theorem point_map (hz : z + z = 0) (x : A) :
    p.point (p.map x) = generated z (x, true) := by
  have he : p.pre (fun t => t = 0) = squareSpan z :=
    funext fun a => propext (p.kernel a)
  rw [point, p.label_map, generated_outer hz, he]

theorem point_eq_iff (b c : B) : p.point b = p.point c ↔ b = c := by
  have h0 : Base (fun t : B => t = 0) := by
    constructor
    · rfl
    · intro a b ha hb
      grind
    · intro a ha
      grind
  rw [point, point, p.label_eq_iff h0]
  simp only [true_and, AddCommGroup.sub_eq_zero_iff]

/-- Cyclic outside subgroups, exactly once each as b ranges over B. -/
theorem cyclic_outside_iff (hz : z + z = 0) (H : A × Bool → Prop) :
    (Cyclic z H ∧ ∃ x, H (x, true)) ↔ ∃ b, H = p.point b := by
  constructor
  · rintro ⟨⟨⟨a, _ | _⟩, rfl⟩, x, hx⟩
    · exact (generated_inner_no_outer z a x hx).elim
    · exact ⟨p.map a, (p.point_map hz a).symm⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨x, rfl⟩ := p.surj b
    rw [p.point_map hz]
    exact ⟨⟨(x, true), rfl⟩, x, generated_self _ _⟩

theorem point_permutes_iff (hz : z + z = 0) (b c : B) :
    Permutes z (p.point b) (p.point c) ↔ b - c + (b - c) = 0 := by
  obtain ⟨x, rfl⟩ := p.surj b
  obtain ⟨y, rfl⟩ := p.surj c
  rw [p.point_map hz, p.point_map hz, cyclic_outer_permutes_iff hz, ← p.map_minus, ← p.plus,
    p.kernel]
  rfl

end Projection

/-! The projection hypothesis has a canonical witness for every allowed square. -/
namespace Base

theorem nat_mem (hU : Base U) (n : Nat) (hx : U x) : U (n • x) := by
  induction n with
  | zero => rw [NatModule.zero_nsmul]; exact hU.zero
  | succ n ih => rw [NatModule.add_one_nsmul]; exact hU.plus ih hx

theorem int_mem (hU : Base U) (n : Int) (hx : U x) : U (n • x) := by
  match n with
  | (k : Nat) =>
    rw [IntModule.zsmul_natCast_eq_nsmul]
    exact hU.nat_mem k hx
  | -(k + 1 : Nat) =>
    rw [IntModule.neg_zsmul, IntModule.zsmul_natCast_eq_nsmul]
    exact hU.neg (hU.nat_mem _ hx)

def congruence (hU : Base U) : Setoid A where
  r a b := U (a - b)
  iseqv := by
    constructor
    · intro a
      rw [AddCommGroup.sub_self]
      exact hU.zero
    · intro a b hab
      rw [← AddCommGroup.neg_sub]
      exact hU.neg hab
    · intro a b c hab hbc
      rw [show a - c = (a - b) + (b - c) by grind -abstractProof]
      exact hU.plus hab hbc

def Factor (hU : Base U) := Quotient hU.congruence

def coset (hU : Base U) (a : A) : hU.Factor := Quotient.mk hU.congruence a

def scale (hU : Base U) (n : Int) : hU.Factor → hU.Factor :=
  Quotient.lift (s := hU.congruence) (fun a => hU.coset (n • a)) (by
    intro a b h
    apply Quotient.sound (s := hU.congruence)
    change U (n • a - n • b)
    rw [← IntModule.zsmul_sub]
    exact hU.int_mem n h)

instance factorModule (hU : Base U) : IntModule hU.Factor where
  zero := hU.coset 0
  add := Quotient.lift₂ (s₁ := hU.congruence) (s₂ := hU.congruence)
    (fun a b => hU.coset (a + b)) (by
      intro a b a' b' ha hb
      apply Quotient.sound (s := hU.congruence)
      change U (a + b - (a' + b'))
      rw [show a + b - (a' + b') = (a - a') + (b - b') by grind -abstractProof]
      exact hU.plus ha hb)
  neg := Quotient.lift (s := hU.congruence) (fun a => hU.coset (-a)) (by
    intro a b h
    apply Quotient.sound (s := hU.congruence)
    change U (-a - -b)
    rw [show -a - -b = -(a - b) by grind -abstractProof]
    exact hU.neg h)
  sub := Quotient.lift₂ (s₁ := hU.congruence) (s₂ := hU.congruence)
    (fun a b => hU.coset (a - b)) (by
      intro a b a' b' ha hb
      apply Quotient.sound (s := hU.congruence)
      change U (a - b - (a' - b'))
      rw [show a - b - (a' - b') = (a - a') - (b - b') by grind -abstractProof]
      exact hU.minus ha hb)
  zsmul := ⟨hU.scale⟩
  nsmul := ⟨fun n => hU.scale n⟩
  add_zero a := Quotient.inductionOn a (fun x => congrArg hU.coset (AddCommMonoid.add_zero x))
  add_comm a b := Quotient.inductionOn₂ a b
    (fun x y => congrArg hU.coset (AddCommMonoid.add_comm x y))
  add_assoc a b c := Quotient.inductionOn₃ a b c
    (fun x y t => congrArg hU.coset (AddCommMonoid.add_assoc x y t))
  neg_add_cancel a := Quotient.inductionOn a
    (fun x => congrArg hU.coset (AddCommGroup.neg_add_cancel x))
  sub_eq_add_neg a b := Quotient.inductionOn₂ a b
    (fun x y => congrArg hU.coset (AddCommGroup.sub_eq_add_neg x y))
  zero_zsmul a := Quotient.inductionOn a (fun x => congrArg hU.coset (IntModule.zero_zsmul x))
  one_zsmul a := Quotient.inductionOn a (fun x => congrArg hU.coset (IntModule.one_zsmul x))
  add_zsmul n m a := Quotient.inductionOn a
    (fun x => congrArg hU.coset (IntModule.add_zsmul n m x))
  zsmul_natCast_eq_nsmul _ _ := rfl

theorem coset_eq_iff (hU : Base U) (a b : A) : hU.coset a = hU.coset b ↔ U (a - b) :=
  ⟨Quotient.exact (s := hU.congruence), Quotient.sound (s := hU.congruence)⟩

end Base

def canonical (hz : z + z = 0) : Projection z (squareSpan_base hz).Factor where
  map := (squareSpan_base hz).coset
  surj b := Quotient.inductionOn b (fun a => ⟨a, rfl⟩)
  plus _ _ := rfl
  kernel a := by
    change (squareSpan_base hz).coset a = (squareSpan_base hz).coset 0 ↔ squareSpan z a
    rw [Base.coset_eq_iff, show a - 0 = a by grind -abstractProof]

namespace Base

theorem join (hU : Base U) (hV : Base V) : Base (SumMem U V) where
  zero := ⟨0, 0, hU.zero, hV.zero, AddCommMonoid.add_zero _⟩
  plus := by
    rintro _ _ ⟨a, b, ha, hb, rfl⟩ ⟨x, y, hx, hy, rfl⟩
    exact ⟨a + x, b + y, hU.plus ha hx, hV.plus hb hy, by grind⟩
  neg := by
    rintro _ ⟨a, b, ha, hb, rfl⟩
    exact ⟨-a, -b, hU.neg ha, hV.neg hb, by grind⟩

theorem left_in (hV : Base V) (a : A) (ha : U a) : SumMem U V a :=
  ⟨a, 0, ha, hV.zero, AddCommMonoid.add_zero _⟩

theorem right_in (hU : Base U) (a : A) (ha : V a) : SumMem U V a :=
  ⟨0, a, hU.zero, ha, AddCommMonoid.zero_add _⟩

theorem join_le_iff {D : A → Prop} (hU : Base U) (hV : Base V) (hD : Base D) :
    (∀ a, SumMem U V a → D a) ↔ (∀ a, U a → D a) ∧ (∀ a, V a → D a) := by
  constructor
  · intro h
    exact ⟨fun a ha => h _ (hV.left_in a ha), fun a ha => h _ (hU.right_in a ha)⟩
  · rintro ⟨hl, hr⟩ _ ⟨a, b, ha, hb, rfl⟩
    exact hD.plus (hl a ha) (hr b hb)

def project (hU : Base U) (hV : Base V) (le : ∀ a, U a → V a) : hU.Factor → hV.Factor :=
  Quotient.lift (s := hU.congruence) hV.coset
    (fun a b h => (hV.coset_eq_iff a b).mpr (le _ h))

theorem project_add (hU : Base U) (hV : Base V) (le : ∀ a, U a → V a) (q r : hU.Factor) :
    hU.project hV le (q + r) = hU.project hV le q + hU.project hV le r :=
  Quotient.inductionOn₂ q r (fun _ _ => rfl)

theorem project_onto (hU : Base U) (hV : Base V) (le : ∀ a, U a → V a) (t : hV.Factor) :
    ∃ q, hU.project hV le q = t := Quotient.inductionOn t (fun a => ⟨hU.coset a, rfl⟩)

end Base

namespace Projection

variable {B : Type} [IntModule B] (p : Projection z B)
variable {S T : B → Prop}

/-- The parameter for a given S is genuinely an element of B/S. -/
def extLabel (hS : Base S) : hS.Factor → (A × Bool → Prop) :=
  Quotient.lift (s := hS.congruence) (p.label S)
    (fun b c h => (p.label_eq_iff hS b c).mpr ⟨rfl, h⟩)

theorem extLabel_range (H : A × Bool → Prop) :
    (Sub z H ∧ ∃ a, H (a, true)) ↔
      ∃ S : B → Prop, ∃ hS : Base S, ∃ q : hS.Factor, H = p.extLabel hS q := by
  rw [p.outside_iff]
  constructor
  · rintro ⟨S, b, hS, rfl⟩
    exact ⟨S, hS, hS.coset b, rfl⟩
  · rintro ⟨S, hS, q, rfl⟩
    exact Quotient.inductionOn q (fun b => ⟨S, b, hS, rfl⟩)

theorem extLabel_base {hS : Base S} {hT : Base T} (q : hS.Factor) (r : hT.Factor) :
    p.extLabel hS q = p.extLabel hT r → S = T := by
  refine Quotient.inductionOn₂ q r ?_
  intro a b he
  exact ((p.label_eq_iff hS a b).mp he).1

theorem extLabel_injective (hS : Base S) (q r : hS.Factor) :
    p.extLabel hS q = p.extLabel hS r ↔ q = r := by
  refine Quotient.inductionOn₂ q r ?_
  intro a b
  change p.label S a = p.label S b ↔ hS.coset a = hS.coset b
  rw [p.label_eq_iff hS, hS.coset_eq_iff, and_iff_right rfl]

/-- The actual coset product test, using the two projections to B/(S+T). -/
theorem extLabel_permutes_iff (hS : Base S) (hT : Base T) (q : hS.Factor) (r : hT.Factor) :
    Permutes z (p.extLabel hS q) (p.extLabel hT r) ↔
      let hD := hS.join hT
      let d := hS.project hD hT.left_in q - hT.project hD hS.right_in r
      d + d = 0 := by
  refine Quotient.inductionOn₂ q r ?_
  intro a b
  let hD := hS.join hT
  change Permutes z (p.label S a) (p.label T b) ↔
    hD.coset (a - b + (a - b)) = hD.coset 0
  rw [p.label_permutes_iff hS hT, hD.coset_eq_iff, show a - b + (a - b) - 0 =
    a - b + (a - b) by grind]

end Projection

/-! Connection with the finite sums in Counts.lean.

A model presents the subgroup lattice by points (subgroup predicates) and
types. We require the supplied sizes and coset lists to be correct. The
index-two flags, quotient maps and pair statistic are derived below.
-/
namespace Lattice

open Dicyclic.Counts
open scoped Classical

variable {B T : Type} [IntModule B] [DecidableEq T]

abbrev Point (B : Type) [IntModule B] := {S : B → Prop // Base S}
abbrev Space (s : Point B) := s.property.Factor

noncomputable def ind (S : B → Prop) (a : B) := if S a then 1 else 0

theorem mono {X : Type} (d : Domain X) {f g : X → Nat} (le : ∀ x, f x ≤ g x) :
    d.sum f ≤ d.sum g := by
  unfold Domain.sum
  induction d.items with
  | nil => exact Nat.le_refl _
  | cons a l ih => exact Nat.add_le_add (le a) ih

theorem eq_of_sum {X : Type} (d : Domain X) {f g : X → Nat} (le : ∀ x, f x ≤ g x)
    (he : d.sum f = d.sum g) (x : X) : f x = g x := by
  apply Classical.byContradiction
  intro hn
  have h : ∀ y, f y + (if x = y then 1 else 0) ≤ g y := by
    intro y
    by_cases hy : x = y
    · subst y
      rw [ite_eq_left rfl]
      have := le x
      omega
    · simpa [hy] using le y
  have hs := mono d h
  rw [d.add, d.single x (fun _ => 1), he] at hs
  omega

/-- Translation identifies each coset with its kernel. -/
theorem fiber_card (d : Domain B) (s : Point B) (q : Space s) :
    d.sum (ind (fun a => s.property.coset a = q)) = d.sum (ind s.val) := by
  refine Quotient.inductionOn q ?_
  intro b
  rw [← d.translate (ind s.val) (-b)]
  apply d.congr
  intro a
  change ind (fun a => s.property.coset a = s.property.coset b) a = _
  simp only [ind, s.property.coset_eq_iff, AddCommGroup.sub_eq_add_neg]

theorem zero_iff (s : Point B) (a : B) :
    s.property.coset a = 0 ↔ s.val a := by
  change s.property.coset a = s.property.coset 0 ↔ _
  rw [s.property.coset_eq_iff, show a - 0 = a by grind]

def two (s : Point B) (q : Space s) (a : B) : Prop :=
  squareSpan q (s.property.coset a)

theorem two_card (d : Domain B) (s : Point B) (q : Space s) (hq : q ≠ 0) :
    d.sum (ind (two s q)) = 2 * d.sum (ind s.val) := by
  rw [Nat.two_mul]
  refine Eq.trans ?_ ((congrArg (· + _) (fiber_card d s 0)).trans (congrArg (_ + ·) (fiber_card d s q)))
  rw [← d.add]
  apply d.congr
  intro a
  simp only [ind, two, squareSpan]
  by_cases h : s.property.coset a = q
  · simp [h, hq]
  · by_cases h0 : s.property.coset a = 0 <;> simp [h0, h, Ne.symm hq]

theorem two_base (s : Point B) (q : Space s) (hq : q + q = 0) : Base (two s q) where
  zero := (squareSpan_base hq).zero
  plus := fun ha hb => (squareSpan_base hq).plus ha hb
  neg := fun ha => (squareSpan_base hq).neg ha

/-- A finite presentation of the subgroup types with actual ambient members
and coset spaces. These hypotheses are solely single-subgroup data. -/
structure Presentation (M : Model (Point B) T) where
  carrier : Domain B
  spaces : ∀ s : Point B, Domain (Space s)
  below : ∀ s t, M.below s t = true ↔ ∀ a, s.val a → t.val a
  order : ∀ s, M.order (M.tag s) = carrier.sum (ind s.val)
  index : ∀ s, (spaces s).card = M.wt s

def related (s : Point B) (q : Space s) (t : Point B) : Prop :=
  Model.invElt q ∧ t.val = two s q

theorem up (s : Point B) (q : Space s) (hq : Model.invElt q) :
    ∃ t, ∀ f, related s q f ↔ t = f := by
  refine ⟨⟨two s q, two_base s q hq.1⟩, ?_⟩
  intro f
  constructor
  · intro h
    exact Subtype.ext h.2.symm
  · rintro rfl
    exact ⟨hq, rfl⟩

namespace Presentation
variable {M : Model (Point B) T} (D : Presentation M)
include D

theorem order_pos (s : Point B) : 0 < M.order (M.tag s) := by
  rw [D.order]
  have hs : ∀ a : B, (if (0 : B) = a then 1 else 0) ≤ ind s.val a := by
    intro a
    by_cases h : (0 : B) = a
    · subst a
      simp [ind, s.property.zero]
    · simp [h]
  have h := mono D.carrier hs
  rw [D.carrier.single 0 (fun _ => 1)] at h
  exact h

theorem related_range (s : Point B) (q : Space s) (t : Point B) (h : related s q t) :
    Model.invElt q ∧ M.covers s t := by
  refine ⟨h.1, (D.below _ _).mpr ?_, ?_⟩
  · intro a ha
    rw [h.2]
    exact .inl ((zero_iff s a).mpr ha)
  · rw [D.order, D.order, h.2, two_card D.carrier s q h.1.2]

theorem new_element (s t : Point B) (ht : M.covers s t) :
    ∃ a, t.val a ∧ ¬s.val a := by
  apply Classical.byContradiction
  intro h
  have e : s = t := by
    apply Subtype.ext
    funext a
    exact propext ⟨(D.below s t).mp ht.1 a, fun ha => Classical.byContradiction
      (fun hna => h ⟨a, ha, hna⟩)⟩
  have hh := ht.2
  rw [← e] at hh
  have hpos := D.order_pos s
  omega

theorem covered_eq (s t : Point B) (ht : M.covers s t) (a : B) (ha : t.val a)
    (na : ¬s.val a) : t.val = two s (s.property.coset a) := by
  have hq : s.property.coset a ≠ 0 := fun h => na ((zero_iff s a).mp h)
  have hin : ∀ b, two s (s.property.coset a) b → t.val b := by
    rintro b (h | h)
    · exact (D.below s t).mp ht.1 _ ((zero_iff s b).mp h)
    · have hsub := (D.below s t).mp ht.1 _ ((s.property.coset_eq_iff _ _).mp h)
      simpa only [AddCommGroup.sub_add_cancel] using t.property.plus hsub ha
  have hle : ∀ b, ind (two s (s.property.coset a)) b ≤ ind t.val b := by
    intro b
    by_cases h : two s (s.property.coset a) b
    · simp [ind, h, hin b h]
    · simp [ind, h]
  have he := ht.2
  rw [D.order, D.order, ← two_card D.carrier s _ hq] at he
  funext b
  apply propext
  refine ⟨?_, hin b⟩
  intro hb
  have h := eq_of_sum D.carrier hle he.symm b
  by_cases hh : two s (s.property.coset a) b
  · exact hh
  · simp [ind, hh, hb] at h

theorem down (s t : Point B) (ht : M.covers s t) :
    ∃ q, ∀ r, related s r t ↔ q = r := by
  obtain ⟨a, ha, na⟩ := D.new_element s t ht
  have hq : s.property.coset a ≠ 0 := fun h => na ((zero_iff s a).mp h)
  have he := D.covered_eq s t ht a ha na
  have hsum : s.property.coset a + s.property.coset a = 0 := by
    have h := t.property.plus ha ha
    rw [he] at h
    change s.property.coset a + s.property.coset a = 0 ∨
      s.property.coset a + s.property.coset a = s.property.coset a at h
    grind
  refine ⟨s.property.coset a, ?_⟩
  intro r
  constructor
  · intro h
    rw [h.2] at ha
    exact Or.resolve_left ha hq
  · rintro rfl
    exact ⟨⟨hsum, hq⟩, he⟩

noncomputable def quotients : M.Quotients Space where
  space := D.spaces
  cardinality := D.index
  project s t h := s.property.project t.property ((D.below _ _).mp h)
  additive s t h := s.property.project_add t.property ((D.below _ _).mp h)
  onto s t h := s.property.project_onto t.property ((D.below _ _).mp h)
  link := related
  link_dec _ _ _ := inferInstance
  link_range := D.related_range
  link_up := up
  link_down := D.down

theorem join_eq (s t : Point B) :
    (M.join s t).val = SumMem s.val t.val := by
  let d : Point B := ⟨SumMem s.val t.val, s.property.join t.property⟩
  have hd : M.below (M.join s t) d = true := (M.join_le s t d).mpr
    ⟨(D.below _ _).mpr t.property.left_in, (D.below _ _).mpr s.property.right_in⟩
  have h := (M.join_le s t _).mp (M.refl _)
  have h' := (s.property.join_le_iff t.property (M.join s t).property).mpr
    ⟨(D.below _ _).mp h.1, (D.below _ _).mp h.2⟩
  exact funext fun a => propext ⟨(D.below _ _).mp hd a, h' a⟩

variable (p : Projection z B)

/-- The summand in the abstract lattice calculation equals the permutation
indicator for two concrete subgroups of the inversion extension. -/
theorem good_pair (s t : Point B) (q : Space s) (r : Space t) :
    let h := (M.join_le s t _).mp (M.refl _)
    Model.doubleZero (D.quotients.project s (M.join s t) h.1 q -
      D.quotients.project t (M.join s t) h.2 r) =
    if Permutes z (p.extLabel s.property q) (p.extLabel t.property r) then 1 else 0 := by
  refine Quotient.inductionOn₂ q r ?_
  intro a b
  let j := M.join s t
  change (if j.property.coset (a - b + (a - b)) = 0 then 1 else 0) =
    if Permutes z (p.label s.val a) (p.label t.val b) then 1 else 0
  simp only [zero_iff, j, D.join_eq, p.label_permutes_iff s.property t.property]

theorem good (s t : Point B) :
    D.quotients.good s t =
    (D.spaces s).sum (fun q => (D.spaces t).sum (fun r =>
      if Permutes z (p.extLabel s.property q) (p.extLabel t.property r) then 1 else 0)) := by
  apply (D.spaces s).congr
  intro q
  apply (D.spaces t).congr
  intro r
  exact D.good_pair p s t q r

theorem external_sum :
    M.points.sum (fun s => M.points.sum (fun t =>
      (D.spaces s).sum (fun q => (D.spaces t).sum (fun r =>
        if Permutes z (p.extLabel s.property q) (p.extLabel t.property r) then 1 else 0)))) =
    M.shapes.sum (fun t => M.F t / M.index t * M.chainFactor t) := by
  refine Eq.trans ?_ D.quotients.success
  apply M.points.congr
  intro s
  apply M.points.congr
  intro t
  exact (D.good p s t).symm

end Presentation

abbrev Family (A : Type) := ((A × Bool → Prop) → Nat) → Nat

/-- Evaluate an indicator on an actual pair of subgroups. -/
noncomputable def indicator (z : A) (H K : A × Bool → Prop) :=
  if Permutes z H K then 1 else 0

noncomputable def pairs (z : A) (F : Family A) := F (fun H => F (indicator z H))

def combined (I O : Family A) : Family A := fun f => I f + O f

/-- Choose all subgroups of A, or just the cyclic ones. -/
def inside {select : Point A → Prop} (I : Domain {s : Point A // select s}) : Family A :=
  fun f => I.sum fun u => f (inner u.val.val)

structure Linear (O : Family A) (e : Nat) : Prop where
  plus : ∀ f g, O (fun K => f K + g K) = O f + O g
  const : ∀ n, O (fun _ => n) = e * n

variable {select : Point A → Prop} (I : Domain {s : Point A // select s})

/-- With an inner and outer enumeration, the denominator is the square of
this total, and the next lemma computes the full ordered numerator. -/
theorem total_count {O : Family A} {e : Nat} (h : Linear O e) :
    combined (inside I) O (fun _ => 1) = I.card + e := by
  rw [combined, h.const, Nat.mul_one]
  rfl

theorem pair_count (z : A) {O : Family A} {e : Nat} (h : Linear O e) :
    pairs z (combined (inside I) O) = I.card^2 + 2 * I.card * e + pairs z O := by
  have hl (u : {s : Point A // select s}) :
      indicator z (inner u.val.val) = fun _ => 1 := by
    funext K
    simp [indicator, inner_permutes z u.val.property K]
  have hr (K : A × Bool → Prop) : inside I (indicator z K) = I.card := by
    apply I.congr
    intro u
    simp [indicator, (inner_permutes z u.val.property K).symm]
  change I.sum (fun u => inside I (indicator z (inner u.val.val)) +
    O (indicator z (inner u.val.val))) +
    O (fun K => inside I (indicator z K) + O (indicator z K)) = _
  simp only [hr, hl, h.const, I.const, Nat.mul_one]
  rw [h.plus (fun _ => I.card) (fun K => O (indicator z K)), h.const]
  unfold pairs
  rw [show inside I (fun _ => 1) = I.card by rfl]
  grind

variable (p : Projection z B)

def cyclicExt (L : Domain B) : Family A := fun f => L.sum (fun b => f (p.point b))

theorem cyclic_linear (L : Domain B) : Linear (cyclicExt p L) L.card :=
  ⟨fun _ _ => L.add _ _, fun n => L.const n⟩

theorem cyclic_sum (hz : z + z = 0) (L : Domain B) :
    pairs z (cyclicExt p L) = L.card * L.sum Model.doubleZero := by
  unfold pairs cyclicExt
  rw [L.swap, ← L.const]
  apply L.congr
  intro c
  refine Eq.trans ?_ (L.translate Model.doubleZero (-c))
  apply L.congr
  intro b
  simp only [indicator, p.point_permutes_iff hz, Model.doubleZero, AddCommGroup.sub_eq_add_neg]

/-- The inner selection for the cyclic count is intrinsic to the ambient group. -/
abbrev CyclicPoint (z : A) := {s : Point A // Cyclic z (inner s.val)}

theorem cyclic_count (hz : z + z = 0) (J : Domain (CyclicPoint z)) (L : Domain B) :
    let F := combined (inside J) (cyclicExt p L)
    F (fun _ => 1) = J.card + L.card ∧
    pairs z F = J.card^2 + 2 * J.card * L.card + L.card * L.sum Model.doubleZero := by
  exact ⟨total_count J (cyclic_linear p L), by
    rw [pair_count J z (cyclic_linear p L), cyclic_sum p hz]⟩

namespace Presentation

variable {M : Model (Point B) T} (D : Presentation M)

def outside : Family A := fun f => M.points.sum fun s =>
  (D.spaces s).sum fun q => f (p.extLabel s.property q)

def E (m : Model (Point B) T) := m.shapes.sum fun t => m.n (m.tag m.top) t * m.index t

theorem outside_linear : Linear (D.outside p) (E M) where
  plus := by
    intro f g
    unfold outside
    rw [← M.points.add]
    apply M.points.congr
    intro s
    exact (D.spaces s).add _ _
  const := by
    intro n
    unfold E outside
    rw [← M.external_count, ← M.points.mulRight]
    apply M.points.congr
    intro s
    rw [(D.spaces s).const, D.index]

theorem outside_pairs :
    pairs z (D.outside p) =
      M.shapes.sum (fun t => M.F t / M.index t * M.chainFactor t) := by
  refine Eq.trans ?_ (D.external_sum p)
  apply M.points.congr
  intro s
  exact (D.spaces s).swap M.points
    (fun q t => (D.spaces t).sum fun r => indicator z (p.extLabel s.property q) (p.extLabel t.property r))

theorem all_count (J : Domain {_s : Point A // True}) :
    let F := combined (inside J) (D.outside p)
    F (fun _ => 1) = J.card + E M ∧
    pairs z F = J.card^2 + 2 * J.card * E M +
      M.shapes.sum (fun t => M.F t / M.index t * M.chainFactor t) := by
  exact ⟨total_count J (D.outside_linear p), by
    rw [pair_count J z (D.outside_linear p), D.outside_pairs p]⟩

end Presentation

/-- The cyclic inner selection agrees with cyclicity in A itself. -/
def span (a t : A) : Prop := ∀ U, Base U → U a → U t

theorem inner_generated (z a : A) :
    generated z (a, false) = inner (span a) := by
  funext g
  apply propext
  rcases g with ⟨b, _ | _⟩
  · constructor
    · intro h U hU ha
      exact h _ (inner_sub z hU) ha
    · intro h L hL ha
      exact h (trace L) hL.base ha
  · exact iff_false_intro (generated_inner_no_outer z a b)

omit [IntModule A] in
theorem inner_eq_iff : inner U = inner V ↔ U = V :=
  ⟨fun h => funext fun a => congrFun h (a, false), congrArg inner⟩

theorem inner_cyclic_iff (z : A) : Cyclic z (inner U) ↔ ∃ a, U = span a := by
  constructor
  · rintro ⟨⟨a, _ | _⟩, h⟩
    · rw [inner_generated, inner_eq_iff] at h
      exact ⟨a, h⟩
    · have hx := generated_self z (a, true)
      rw [← h] at hx
      exact hx.elim
  · rintro ⟨a, rfl⟩
    exact ⟨(a, false), (inner_generated z a).symm⟩

/-- The very labels used in the two nested enumerations. -/
abbrev AllLabels (A B : Type) [IntModule A] [IntModule B] :=
  Sum {_s : Point A // True} (Sigma (Space (B := B)))

abbrev CyclicLabels (z : A) (B : Type) := Sum (CyclicPoint z) B

def allGroup : AllLabels A B → (A × Bool → Prop)
  | .inl u => inner u.val.val
  | .inr ⟨s, q⟩ => p.extLabel s.property q

def cyclicGroup : CyclicLabels z B → (A × Bool → Prop)
  | .inl u => inner u.val.val
  | .inr b => p.point b

theorem distinct_ext (U : A → Prop) (s : Point B) (q : Space s) :
    inner U ≠ p.extLabel s.property q := by
  intro h
  obtain ⟨_, a, ha⟩ := (p.extLabel_range (inner U)).mpr ⟨s.val, s.property, q, h⟩
  exact ha

theorem distinct_point (hz : z + z = 0) (U : A → Prop) (b : B) :
    inner U ≠ p.point b := by
  intro h
  obtain ⟨_, a, ha⟩ := (p.cyclic_outside_iff hz (inner U)).mpr ⟨b, h⟩
  exact ha

theorem all_injective (a b : AllLabels A B) : allGroup p a = allGroup p b → a = b := by
  rcases a with u | ⟨s, q⟩ <;> rcases b with v | ⟨t, r⟩ <;> intro h
  · exact congrArg Sum.inl (Subtype.ext (Subtype.ext (inner_eq_iff.mp h)))
  · exact (distinct_ext p _ t r h).elim
  · exact (distinct_ext p _ s q h.symm).elim
  · have he : s = t := Subtype.ext (p.extLabel_base q r h)
    subst t
    have eq := (p.extLabel_injective s.property q r).mp h
    rw [eq]

theorem cyclic_injective (hz : z + z = 0) (a b : CyclicLabels z B) :
    cyclicGroup p a = cyclicGroup p b → a = b := by
  rcases a with u | x <;> rcases b with v | y <;> intro h
  · exact congrArg Sum.inl (Subtype.ext (Subtype.ext (inner_eq_iff.mp h)))
  · exact (distinct_point p hz _ y h).elim
  · exact (distinct_point p hz _ x h.symm).elim
  · exact congrArg Sum.inr ((p.point_eq_iff x y).mp h)

theorem all_range (H : A × Bool → Prop) : Sub z H ↔ ∃ a, H = allGroup p a := by
  constructor
  · intro h
    by_cases ho : ∃ a, H (a, true)
    · obtain ⟨S, hS, q, he⟩ := (p.extLabel_range H).mp ⟨h, ho⟩
      exact ⟨.inr ⟨⟨S, hS⟩, q⟩, he⟩
    · exact ⟨.inl ⟨⟨trace H, h.base⟩, trivial⟩, Sub.inner_eq (fun a ha => ho ⟨a, ha⟩)⟩
  · rintro ⟨u | ⟨s, q⟩, rfl⟩
    · exact inner_sub z u.val.property
    · exact ((p.extLabel_range _).mpr ⟨s.val, s.property, q, rfl⟩).1

theorem cyclic_range (hz : z + z = 0) (H : A × Bool → Prop) :
    Cyclic z H ↔ ∃ a, H = cyclicGroup p a := by
  constructor
  · intro h
    by_cases ho : ∃ a, H (a, true)
    · obtain ⟨b, he⟩ := (p.cyclic_outside_iff hz H).mp ⟨h, ho⟩
      exact ⟨.inr b, he⟩
    · have hsub : Sub z H := by
        obtain ⟨g, rfl⟩ := h
        exact generated_sub z g
      have he : H = inner (trace H) := Sub.inner_eq (fun a ha => ho ⟨a, ha⟩)
      exact ⟨.inl ⟨⟨trace H, hsub.base⟩, he ▸ h⟩, he⟩
  · rintro ⟨u | b, rfl⟩
    · exact u.property
    · exact ((p.cyclic_outside_iff hz _).mpr ⟨b, rfl⟩).1

end Lattice
end Dicyclic.Inversion

end
section -- Flags

/-! Binary flags for a subgroup of a group of exponent four.
All constructions use ordinary additive groups and actual subgroup predicates.
The flag U=2H ≤ V=H[2] records the possible doubles and the kernel of doubling. -/
namespace Dicyclic.Flags
open Lean.Grind Dicyclic.Inversion Dicyclic.Counts
open scoped Classical
variable {A : Type} [IntModule A]

def W (x : A) := x+x = 0
def dbl (H : A → Prop) (x : A) := ∃ y, H y ∧ y+y = x
def soc (H : A → Prop) (x : A) := H x ∧ W x
def meet (U V : A → Prop) (x : A) := U x ∧ V x

variable {H K U V T : A → Prop}

theorem wbase : Base (@W A _) where
  zero := by unfold W; grind
  plus := by unfold W; grind
  neg := by unfold W; grind

theorem meet_base (u : Base U) (v : Base V) : Base (meet U V) where
  zero := ⟨u.zero,v.zero⟩
  plus := fun h k => ⟨u.plus h.1 k.1,v.plus h.2 k.2⟩
  neg := fun h => ⟨u.neg h.1,v.neg h.2⟩

theorem soc_base (b : Base H) : Base (soc H) := meet_base b wbase

theorem dbl_base (b : Base H) : Base (dbl H) where
  zero := ⟨0,b.zero,by grind⟩
  plus := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,b.plus hx hy,by grind⟩
  neg := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨-x,b.neg hx,by grind⟩

theorem flag (four : ∀ x : A, W (x+x)) (b : Base H) (x : A) (hx : dbl H x) :
    soc H x := by
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨b.plus hy hy,four y⟩

noncomputable def liftOf (H : A → Prop) (x : A) : A :=
  if h : dbl H x then Classical.choose h else 0

theorem lift_spec {x : A} (h : dbl H x) :
    H (liftOf H x) ∧ liftOf H x + liftOf H x = x := by
  simp only [liftOf, dite_eq_left h]
  exact Classical.choose_spec h

theorem fiber (b : Base H) {x y : A} (h : dbl H x) :
    H y ∧ y+y=x ↔ soc H (y - liftOf H x) := by
  obtain ⟨h1,h2⟩ := lift_spec h
  constructor
  · intro hy
    refine ⟨b.minus hy.1 h1, ?_⟩
    unfold W
    grind
  · rintro ⟨hy,e⟩
    have := b.plus hy h1
    unfold W at e
    rw [show y-liftOf H x+liftOf H x=y by grind] at this
    exact ⟨this,by grind⟩

theorem plus_defect (b : Base H) {x y : A} (hx : dbl H x) (hy : dbl H y) :
    soc H (liftOf H x + liftOf H y - liftOf H (x+y)) := by
  obtain ⟨h1,h2⟩ := lift_spec hx
  obtain ⟨h3,h4⟩ := lift_spec hy
  exact (fiber b ((dbl_base b).plus hx hy)).mp ⟨b.plus h1 h3,by grind⟩

def common (H K : A → Prop) := meet (dbl H) (dbl K)
def kernelSum (H K : A → Prop) := SumMem (soc H) (soc K)
noncomputable def diff (H K : A → Prop) (x : A) := liftOf H x - liftOf K x

theorem diff_mem {x : A} (hx : common H K x) : W (diff H K x) := by
  have a := (lift_spec hx.1).2
  have b := (lift_spec hx.2).2
  unfold diff W
  grind

theorem diff_add (h : Base H) (k : Base K) {x y : A}
    (hx : common H K x) (hy : common H K y) :
    kernelSum H K (diff H K x + diff H K y - diff H K (x+y)) := by
  refine ⟨_,_,plus_defect h hx.1 hy.1,
    (soc_base k).neg (plus_defect k hx.2 hy.2), ?_⟩
  unfold diff
  grind

/-- The extra part of the sum in the two-torsion space is exactly
the image of the difference of the two sections, modulo V+V'. -/
theorem sum_image (h : Base H) (k : Base K) (z : A) :
    soc (SumMem H K) z ↔ ∃ x, common H K x ∧ kernelSum H K (z - diff H K x) := by
  constructor
  · rintro ⟨⟨a,b,ha,hb,rfl⟩,eq⟩
    unfold W at eq
    have x : dbl H (a+a) := ⟨a,ha,rfl⟩
    have y : dbl K (a+a) := ⟨-b,k.neg hb,by grind⟩
    refine ⟨_,⟨x,y⟩,_,_,(fiber h x).mp ⟨ha,rfl⟩,
      (soc_base k).neg ((fiber k y).mp ⟨k.neg hb,by grind⟩),?_⟩
    unfold diff
    grind
  · rintro ⟨x,hx,a,b,⟨ha,wa⟩,⟨hb,wb⟩,eq⟩
    have w := diff_mem hx
    refine ⟨⟨_,_,h.plus ha (lift_spec hx.1).1,k.minus hb (lift_spec hx.2).1,?_⟩,?_⟩
    · unfold diff at eq
      grind
    · rw [show z = a + b + diff H K x by grind]
      exact wbase.plus (wbase.plus wa wb) w

/-- A partially defined map on an elementary abelian subgroup. -/
structure LinearOn (S : A → Prop) (f : A → A) : Prop where
  target : ∀ {x}, S x → W (f x)
  plus : ∀ {x y}, S x → S y → f (x+y) = f x + f y

theorem linear_extension (d : Domain A) {S : A → Prop} (s : Base S)
    (u : Base U) (sub : ∀ x, S x → U x) (wu : ∀ x, U x → W x)
    (R : A → A → Prop)
    (add : ∀ {x y a b}, U x → U y → R x a → R y b → R (x+y) (a+b))
    (sur : ∀ x, U x → ∃ a, W a ∧ R x a)
    (f : A → A) (lf : LinearOn S f) (rf : ∀ x, S x → R x (f x)) :
    ∃ g, LinearOn U g ∧ (∀ x, U x → R x (g x)) ∧ ∀ x, S x → g x = f x := by
  have step (xs : List A) :
      ∃ (T : A → Prop) (g : A → A), Base T ∧ (∀ x, T x → U x) ∧
        LinearOn T g ∧ (∀ x, T x → R x (g x)) ∧ (∀ x, S x → T x ∧ g x = f x) ∧
        ∀ x, x ∈ xs → U x → T x := by
    induction xs with
    | nil => exact ⟨S,f,s,sub,lf,rf,fun _ h => ⟨h,rfl⟩,by simp⟩
    | cons z xs ih =>
      obtain ⟨T,g,t,tu,lg,rg,old,all⟩ := ih
      by_cases h : U z ∧ ¬ T z
      · obtain ⟨a,wa,ra⟩ := sur z h.1
        let P (x : A) := T x ∨ T (x-z)
        let k (x : A) := if T x then g x else g (x-z) + a
        have wz := wu z h.1
        unfold W at wz wa
        have alt {x : A} (hx : T (x-z)) : ¬ T x := by
          intro e
          have := t.minus e hx
          rw [show x - (x-z) = z by grind] at this
          exact h.2 this
        have pb : Base P := by
          refine ⟨.inl t.zero,?_,?_⟩
          · rintro x y (x1|x2) (y1|y2)
            · exact .inl (t.plus x1 y1)
            · exact .inr (by rw [show x+y-z=x+(y-z) by grind]; exact t.plus x1 y2)
            · exact .inr (by rw [show x+y-z=x-z+y by grind]; exact t.plus x2 y1)
            · exact .inl (by rw [show x+y=x-z+(y-z) by grind]; exact t.plus x2 y2)
          · rintro x (hx|hx)
            · exact .inl (t.neg hx)
            · exact .inr (by rw [show -x-z= -(x-z) by grind]; exact t.neg hx)
        have id1 {x : A} (hx : T x) : k x = g x := ite_eq_left hx
        have id2 {x : A} (hx : T x) : k (x+z) = g x + a := by
          have e : x+z-z=x := by grind
          unfold k
          rw [ite_eq_right (alt (e.symm ▸ hx)), e]
        refine ⟨P,k,pb,?_,⟨?_,?_⟩,?_,?_,?_⟩
        · rintro x (hx|hx)
          · exact tu x hx
          · simpa only [show x-z+z=x by grind] using u.plus (tu _ hx) h.1
        · rintro x (hx|hx)
          · rw [id1 hx]; exact lg.target hx
          · simp only [k, ite_eq_right (alt hx)]
            exact wbase.plus (lg.target hx) wa
        · rintro x y (hx|hx) (hy|hy)
          · rw [id1 (t.plus hx hy),id1 hx,id1 hy,lg.plus hx hy]
          · have aux := id2 (t.plus hx hy)
            rw [show x+(y-z)+z=x+y by grind,lg.plus hx hy] at aux
            rw [aux,id1 hx,show k y=g (y-z)+a from ite_eq_right (alt hy)]
            grind
          · have aux := id2 (t.plus hx hy)
            rw [show x-z+y+z=x+y by grind,lg.plus hx hy] at aux
            rw [aux,id1 hy,show k x=g (x-z)+a from ite_eq_right (alt hx)]
            grind
          · have aux := id1 (t.plus hx hy)
            rw [lg.plus hx hy,show x-z+(y-z)=x+y by grind] at aux
            rw [aux,show k x=g (x-z)+a from ite_eq_right (alt hx),
              show k y=g (y-z)+a from ite_eq_right (alt hy)]
            grind
        · rintro x (hx|hx)
          · rw [id1 hx]; exact rg _ hx
          · rw [show k x=g (x-z)+a from ite_eq_right (alt hx)]
            simpa only [show x-z+z=x by grind] using add (tu _ hx) h.1 (rg _ hx) ra
        · intro x hx
          exact ⟨.inl (old x hx).1,(id1 (old x hx).1).trans (old x hx).2⟩
        · intro x hx hu
          rcases List.mem_cons.mp hx with rfl|he
          · exact .inr (by rw [show x-x=0 by grind]; exact t.zero)
          · exact .inl (all x he hu)
      · refine ⟨T,g,t,tu,lg,rg,old,?_⟩
        intro x hx hu
        rcases List.mem_cons.mp hx with rfl|he
        · exact Classical.byContradiction (fun e => h ⟨hu,e⟩)
        · exact all x he hu
  obtain ⟨T,g,_,tu,lg,rg,old,all⟩ := step d.items
  have e : T=U := funext fun x => propext ⟨tu x,all x (d.complete x)⟩
  subst T
  exact ⟨g,lg,rg,fun x hx => (old x hx).2⟩

/-- A representative of a linear map with values in W/T. -/
structure ModMap (S T : A → Prop) (p : A → A) : Prop where
  mem : ∀ {x}, S x → W (p x)
  add : ∀ {x y}, S x → S y → T (p x + p y - p (x+y))

theorem diff_linear (h : Base H) (k : Base K) :
    ModMap (common H K) (kernelSum H K) (diff H K) :=
  ⟨diff_mem, diff_add h k⟩

theorem lift_and_extend (d : Domain A) (u : Base U) (t : Base T)
    (wu : ∀ x, U x → W x) {p : A → A} (hp : ModMap U T p) :
    ∃ g, LinearOn W g ∧ ∀ x, U x → T (g x - p x) := by
  let S (x : A) := x = 0
  have s : Base S := ⟨rfl,by unfold S; grind,by unfold S; grind⟩
  have f : LinearOn S (fun _ : A => 0) := ⟨fun _ => wbase.zero, by intros; grind⟩
  have e : T (0 - p 0) := by
    have a := t.neg (hp.add u.zero u.zero)
    rw [show (0:A)+0=0 by grind] at a
    rwa [show 0-p 0= -(p 0 + p 0-p 0) by grind]
  have add : ∀ {x y a b : A}, U x → U y → T (a-p x) → T (b-p y) →
      T (a+b-p (x+y)) := by
    intro x y a b hx hy ha hb
    rw [show a+b-p (x+y)=(a-p x)+(b-p y)+(p x+p y-p (x+y)) by grind]
    exact t.plus (t.plus ha hb) (hp.add hx hy)
  obtain ⟨g,lg,rg,_⟩ := linear_extension d s u (by rintro _ rfl; exact u.zero) wu
    (fun x a => T (a-p x)) add
    (fun x hx => ⟨p x,hp.mem hx,by rw [show p x-p x=0 by grind];exact t.zero⟩)
    _ f (by rintro _ rfl;exact e)
  obtain ⟨k,lk,_,eq⟩ := linear_extension d u wbase wu (fun _ h => h)
    (fun _ _ => True) (by intros; trivial) (fun _ _ => ⟨0,wbase.zero,trivial⟩)
    _ lg (fun _ _ => trivial)
  exact ⟨k,lk,fun x hx => by rw [eq x hx];exact rg x hx⟩

def twist (f : A → A) (x : A) := x + f (x+x)
def move (f : A → A) (H : A → Prop) (x : A) := H (twist f x)

variable {f : A → A}
variable (four : ∀ x : A, W (x+x)) (l : LinearOn W f)

include four l in
theorem twist_double (x : A) : twist f x + twist f x = x+x := by
  have e := l.target (four x)
  unfold W at e
  unfold twist
  grind

include four l in
theorem involution (x : A) : twist f (twist f x) = x := by
  have e := l.target (four x)
  unfold W at e
  rw [twist,twist_double four l,twist]
  grind

include four l in
theorem twist_plus (x y : A) : twist f (x+y) = twist f x + twist f y := by
  unfold twist
  rw [show x+y+(x+y)=x+x+(y+y) by grind,l.plus (four x) (four y)]
  grind

include l in
theorem twist_fix (x : A) (hx : W x) : twist f x = x := by
  have h := l.plus wbase.zero wbase.zero
  rw [show (0:A)+0=0 by grind] at h
  rw [twist,hx]
  grind

include four l in
theorem move_base (h : Base H) : Base (move f H) where
  zero := by unfold move; rw [twist_fix l _ wbase.zero];exact h.zero
  plus := by
    intro a b ha hb
    unfold move
    rw [twist_plus four l]
    exact h.plus ha hb
  neg := by
    intro a ha
    have e := twist_plus four l a (-a)
    rw [show a + -a = 0 by grind,twist_fix l _ wbase.zero] at e
    unfold move
    rw [show twist f (-a) = -twist f a by grind]
    exact h.neg ha

include four l in
theorem move_dbl (H : A → Prop) : dbl (move f H) = dbl H := by
  funext x
  apply propext
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,hy,twist_double four l y⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨twist f y,by unfold move;rw [involution four l]; exact hy,twist_double four l y⟩

include l in
theorem move_soc (H : A → Prop) : soc (move f H) = soc H := by
  funext x
  by_cases e : W x
  · simp only [soc,move,twist_fix l x e]
  · simp [soc,e]

/-- Actual subgroups with a specified flag. -/
def realization (U V H : A → Prop) := Base H ∧ dbl H = U ∧ soc H = V
abbrev Fiber (U V : A → Prop) := { H // realization U V H }

def shift (four : ∀ x : A, W (x+x)) (l : LinearOn W f) (H : Fiber U V) : Fiber U V :=
  ⟨move f H.val,move_base four l H.property.1,
   (move_dbl four l _).trans H.property.2.1,(move_soc l _).trans H.property.2.2⟩

include four l in
theorem shift_twice (H : Fiber U V) : shift four l (shift four l H) = H := by
  apply Subtype.ext
  funext x
  exact congrArg H.val (involution four l x)

include four l in
theorem section_change (H : Fiber U V) {x : A} (hx : U x) :
    V (liftOf (shift four l H).val x - liftOf H.val x - f x) := by
  have hx₁ : dbl H.val x := H.property.2.1.symm ▸ hx
  have hx₂ : dbl (shift four l H).val x := (shift four l H).property.2.1.symm ▸ hx
  obtain ⟨hy,ey⟩ := lift_spec hx₁
  have eq : twist f (liftOf H.val x) = liftOf H.val x + f x := by rw [twist,ey]
  have hy₂ : (shift four l H).val (twist f (liftOf H.val x)) := by
    change H.val (twist f (twist f _))
    rw [involution four l]
    exact hy
  have aux := (soc_base (shift four l H).property.1).neg
    ((fiber (shift four l H).property.1 hx₂).mp
      ⟨hy₂,(twist_double four l _).trans ey⟩)
  rw [(shift four l H).property.2.2,eq] at aux
  rwa [show liftOf (shift four l H).val x - liftOf H.val x - f x =
    -(liftOf H.val x + f x - liftOf (shift four l H).val x) by grind]

variable {U' V' : A → Prop}

def realizes (K : Fiber U' V') (p : A → A) (H : Fiber U V) : Prop :=
  ∀ x, meet U U' x → SumMem V V' (diff H.val K.val x - p x)

noncomputable def frequency (hs : Domain (Fiber U V)) (K : Fiber U' V') (p : A → A) :=
  hs.sum (fun H => if realizes K p H then 1 else 0)

theorem sub_map {p q : A → A} (t : Base T)
    (m : ModMap U T p) (n : ModMap U T q) : ModMap U T (fun x => q x - p x) where
  mem := fun hx => wbase.minus (n.mem hx) (m.mem hx)
  add := by
    intro x y hx hy
    rw [show q x-p x+(q y-p y)-(q (x+y)-p (x+y))=
         (q x+q y-q (x+y))-(p x+p y-p (x+y)) by grind]
    exact t.minus (n.add hx hy) (m.add hx hy)

/- Conditional uniformity, tested against any two maps to W/(V+V').
Every linear map is given by its representatives, with no assumption that
those representatives themselves are additive. -/
include four in
theorem uniform_difference (d : Domain A) (hs : Domain (Fiber U V))
    (H₀ : Fiber U V) (K : Fiber U' V') {p q : A → A}
    (m : ModMap (meet U U') (SumMem V V') p)
    (n : ModMap (meet U U') (SumMem V V') q) :
    frequency hs K p = frequency hs K q := by
  have u : Base U := H₀.property.2.1 ▸ dbl_base H₀.property.1
  have v : Base V := H₀.property.2.2 ▸ soc_base H₀.property.1
  have u' : Base U' := K.property.2.1 ▸ dbl_base K.property.1
  have v' : Base V' := K.property.2.2 ▸ soc_base K.property.1
  have j := meet_base u u'
  have t := v.join v'
  have wj : ∀ x, meet U U' x → W x := by
    intro x hx
    have he := hx.1
    rw [← H₀.property.2.1] at he
    exact (flag four H₀.property.1 x he).2
  obtain ⟨f,lf,ef⟩ := lift_and_extend d j t wj (sub_map t m n)
  unfold frequency
  rw [← hs.reindex (shift four lf) (shift four lf) (shift_twice four lf)
    (shift_twice four lf) (fun H => if realizes K q H then 1 else 0)]
  apply hs.congr
  intro H
  have he : realizes K p H ↔ realizes K q (shift four lf H) := by
    have delta (x : A) (hx : meet U U' x) :
        SumMem V V' ((diff (shift four lf H).val K.val x-q x) -
          (diff H.val K.val x-p x)) := by
      have e := t.plus (v'.left_in _ (section_change four lf H hx.1)) (ef x hx)
      unfold diff
      rwa [show liftOf (shift four lf H).val x - liftOf K.val x - q x -
        (liftOf H.val x - liftOf K.val x - p x) =
        liftOf (shift four lf H).val x - liftOf H.val x - f x + (f x - (q x - p x)) by grind]
    constructor
    · intro h x hx
      have aux := t.plus (delta x hx) (h x hx)
      rwa [show diff (shift four lf H).val K.val x - q x =
        ((diff (shift four lf H).val K.val x - q x) - (diff H.val K.val x - p x))
          + (diff H.val K.val x - p x) by grind]
    · intro h x hx
      have aux := t.minus (h x hx) (delta x hx)
      rwa [show diff H.val K.val x - p x = (diff (shift four lf H).val K.val x - q x) -
        ((diff (shift four lf H).val K.val x - q x) - (diff H.val K.val x - p x)) by grind]
  simp only [he]

end Dicyclic.Flags

end
section -- GroupTypes

/-!
Finite realization of the abelian subgroup types. The only enumeration supplied
to the construction is a list of the elements of the ambient abelian group.
-/

namespace Dicyclic.Types

open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open scoped Classical

variable {X Y : Type}

theorem prune (l : List X) : ∃ r : List X, r.Nodup ∧ ∀ x, x ∈ r ↔ x ∈ l := by
  induction l with
  | nil => exact ⟨[], by simp, fun _ => Iff.rfl⟩
  | cons a l ih =>
    obtain ⟨r, hr, hm⟩ := ih
    by_cases h : a ∈ r
    · refine ⟨r, hr, ?_⟩
      intro x
      rw [List.mem_cons, ← hm]
      exact ⟨Or.inr, fun hx => hx.elim (fun e => e.symm ▸ h) id⟩
    · refine ⟨a :: r, List.nodup_cons.mpr ⟨h, hr⟩, ?_⟩
      intro x
      rw [List.mem_cons, List.mem_cons, hm]

noncomputable def enumerate (l : List X) (all : ∀ x, x ∈ l) : Domain X :=
  ⟨Classical.choose (prune l), (Classical.choose_spec (prune l)).1,
    fun x => ((Classical.choose_spec (prune l)).2 x).mpr (all x)⟩

noncomputable def ontoDomain (d : Domain X) (f : X → Y) (hf : Function.Surjective f) :
    Domain Y :=
  enumerate (d.items.map f) (by
    intro y
    obtain ⟨x, rfl⟩ := hf y
    exact List.mem_map.mpr ⟨x, d.complete x, rfl⟩)

noncomputable def restrict (d : Domain X) (p : X → Prop) : Domain {x // p x} :=
  enumerate (d.items.filterMap (fun x => if h : p x then some ⟨x, h⟩ else none)) (by
    rintro ⟨x, hx⟩
    exact List.mem_filterMap.mpr ⟨x, d.complete x, by simp [hx]⟩)

def masks : List X → List (X → Prop)
  | [] => [fun _ => False]
  | x :: l => masks l ++ (masks l).map (fun p y => y = x ∨ p y)

theorem masks_cover (p : X → Prop) (l : List X) :
    ∃ q ∈ masks l, ∀ x, q x ↔ p x ∧ x ∈ l := by
  induction l with
  | nil => exact ⟨_, List.mem_cons_self, by simp⟩
  | cons a l ih =>
    obtain ⟨q, hq, he⟩ := ih
    by_cases h : p a
    · refine ⟨_, List.mem_append.mpr (.inr (List.mem_map.mpr ⟨q, hq, rfl⟩)), ?_⟩
      intro x
      simp only [he, List.mem_cons]
      grind -abstractProof
    · refine ⟨q, List.mem_append.mpr (.inl hq), ?_⟩
      intro x
      rw [he, List.mem_cons]
      grind -abstractProof

noncomputable def predicates (d : Domain X) : Domain (X → Prop) :=
  enumerate (masks d.items) (by
    intro p
    obtain ⟨q, hq, he⟩ := masks_cover p d.items
    have e : q = p := funext fun x => propext ((he x).trans (and_iff_left (d.complete x)))
    rwa [← e])

noncomputable def quotientDomain (d : Domain X) (s : Setoid X) : Domain (Quotient s) :=
  ontoDomain d (Quotient.mk s) Quotient.exists_rep

theorem positive (d : Domain X) (x : X) : 0 < d.card := by
  have h := mono (f := fun y => if x = y then 1 else 0) (g := fun _ => 1) d
    (by intro y; split <;> omega)
  rw [d.single x (fun _ => 1)] at h
  exact h

theorem cardinal_eq (d e : Domain X) : d.card = e.card := by
  have h := matching d e (fun _ => True) (fun _ => True) (fun x y => x = y)
    (fun _ _ _ => ⟨trivial, trivial⟩) (fun x _ => ⟨x, fun _ => Iff.rfl⟩)
    (fun y _ => ⟨y, fun _ => eq_comm⟩)
  simpa only [ite_true, Domain.card] using h

theorem uniform_divides [IntModule X] [IntModule Y] (d : Domain X) (e : Domain Y)
    (f : X → Y) (hp : ∀ x y, f (x + y) = f x + f y) (hs : Function.Surjective f) :
    e.card ∣ d.card := by
  have h := d.uniform e f hp hs (fun y => if (0 : Y) = y then 1 else 0)
  rw [e.single 0 (fun _ => 1), Nat.mul_one, Nat.mul_comm] at h
  exact ⟨_, h.symm⟩

variable {B : Type} [IntModule B] {s t u : Point B}

/-- Additive maps on subgroups. Values on the complement are ignored. -/
structure Hom (s t : Point B) where
  map : B → B
  mem : ∀ a, s.val a → t.val (map a)
  plus : ∀ a b, s.val a → s.val b → map (a+b) = map a + map b

structure Iso (s t : Point B) where
  f : Hom s t
  g : Hom t s
  left : ∀ a, s.val a → g.map (f.map a) = a
  right : ∀ a, t.val a → f.map (g.map a) = a

namespace Hom

def identity (s : Point B) : Hom s s := ⟨id, fun _ h => h, fun _ _ _ _ => rfl⟩

def thenMap (f : Hom s t) (g : Hom t u) : Hom s u where
  map := g.map ∘ f.map
  mem a ha := g.mem _ (f.mem a ha)
  plus a b ha hb := by
    simp only [Function.comp_apply, f.plus a b ha hb, g.plus _ _ (f.mem a ha) (f.mem b hb)]

theorem zero (f : Hom s t) : f.map 0 = 0 := by
  have h := f.plus 0 0 s.property.zero s.property.zero
  rw [AddCommMonoid.zero_add] at h
  grind -abstractProof

theorem neg (f : Hom s t) (a : B) (ha : s.val a) : f.map (-a) = -f.map a := by
  have h := f.plus (-a) a (s.property.neg ha) ha
  rw [AddCommGroup.neg_add_cancel, f.zero] at h
  grind -abstractProof

def image (f : Hom s t) (u : Point B) (le : ∀ a, u.val a → s.val a) : Point B :=
  ⟨fun b => ∃ a, u.val a ∧ f.map a = b, by
    constructor
    · exact ⟨0, u.property.zero, f.zero⟩
    · rintro x y ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a+b, u.property.plus ha hb, f.plus _ _ (le _ ha) (le _ hb)⟩
    · rintro x ⟨a, ha, rfl⟩
      exact ⟨-a, u.property.neg ha, f.neg a (le _ ha)⟩⟩

theorem image_le (f : Hom s t) (u : Point B) (le : ∀ a, u.val a → s.val a) :
    ∀ a, (f.image u le).val a → t.val a := by
  rintro _ ⟨a, ha, rfl⟩
  exact f.mem a (le _ ha)

end Hom

namespace Iso

def identity (s : Point B) : Iso s s :=
  ⟨.identity s, .identity s, fun _ _ => rfl, fun _ _ => rfl⟩

def symm (e : Iso s t) : Iso t s := ⟨e.g, e.f, e.right, e.left⟩

def trans (e : Iso s t) (r : Iso t u) : Iso s u where
  f := e.f.thenMap r.f
  g := r.g.thenMap e.g
  left a ha := by
    change e.g.map (r.g.map (r.f.map (e.f.map a))) = a
    rw [r.left _ (e.f.mem a ha), e.left a ha]
  right a ha := by
    change r.f.map (e.f.map (e.g.map (r.g.map a))) = a
    rw [e.right _ (r.g.mem a ha), r.right a ha]

def restrict (e : Iso s t) (u : Point B) (le : ∀ a, u.val a → s.val a) :
    Iso u (e.f.image u le) where
  f := ⟨e.f.map, fun a ha => ⟨a, ha, rfl⟩, fun a b ha hb => e.f.plus a b (le _ ha) (le _ hb)⟩
  g := ⟨e.g.map, by
    rintro _ ⟨a, ha, rfl⟩
    rwa [e.left _ (le _ ha)],
    fun a b ha hb => e.g.plus a b (e.f.image_le u le _ ha) (e.f.image_le u le _ hb)⟩
  left a ha := e.left _ (le _ ha)
  right a ha := e.right _ (e.f.image_le u le _ ha)

theorem inverse_image (e : Iso s t) (u : Point B) (le : ∀ a, u.val a → s.val a) :
    e.g.image (e.f.image u le) (e.f.image_le u le) = u := by
  apply Subtype.ext
  funext a
  apply propext
  constructor
  · rintro ⟨b, ⟨x, hx, rfl⟩, rfl⟩
    rwa [e.left _ (le _ hx)]
  · intro ha
    exact ⟨_, ⟨a, ha, rfl⟩, e.left a (le _ ha)⟩

theorem order_eq (e : Iso s t) (d : Domain B) :
    d.sum (ind s.val) = d.sum (ind t.val) := by
  refine matching d d s.val t.val (fun a b => s.val a ∧ e.f.map a = b) ?_ ?_ ?_
  · rintro a b ⟨ha, rfl⟩
    exact ⟨ha, e.f.mem _ ha⟩
  · intro a ha
    exact ⟨e.f.map a, fun b => and_iff_right ha⟩
  · intro b hb
    refine ⟨e.g.map b, ?_⟩
    intro a
    constructor
    · rintro ⟨ha, rfl⟩
      exact e.left _ ha
    · rintro rfl
      exact ⟨e.g.mem _ hb, e.right _ hb⟩

end Iso

noncomputable def points (d : Domain B) : Domain (Point B) := restrict (predicates d) Base
noncomputable def spaces (d : Domain B) (s : Point B) : Domain (Space s) :=
  quotientDomain d s.property.congruence

theorem lagrange (d : Domain B) (s : Point B) (r : Domain (Space s)) :
    d.card = d.sum (ind s.val) * r.card := by
  have hh := d.uniform r s.property.coset (fun _ _ => rfl)
    (fun q => Quotient.inductionOn q (fun a => ⟨a, rfl⟩))
    (fun q => if (0 : Space s) = q then 1 else 0)
  rw [r.single 0 (fun _ => 1), Nat.mul_one] at hh
  rw [← hh]
  apply congrArg (· * r.card)
  apply d.congr
  intro a
  simp only [ind, eq_comm (a := (0 : Space s)), zero_iff]

theorem order_positive (d : Domain B) (s : Point B) : 0 < d.sum (ind s.val) := by
  have h := positive d 0
  rw [lagrange d s (spaces d s)] at h
  exact Nat.pos_of_mul_pos_right h

theorem order_strict (d : Domain B) (s t : Point B)
    (le : ∀ a, s.val a → t.val a) (ne : s ≠ t) :
    d.sum (ind s.val) < d.sum (ind t.val) := by
  have hh : ∀ a, ind s.val a ≤ ind t.val a := by
    intro a
    by_cases h : s.val a
    · simp [ind, h, le a h]
    · simp [ind, h]
  have hl := mono d hh
  apply Nat.lt_of_le_of_ne hl
  intro he
  apply ne
  apply Subtype.ext
  funext a
  apply propext
  refine ⟨le a, ?_⟩
  intro ha
  have hm := eq_of_sum d hh he a
  by_cases hs : s.val a
  · exact hs
  · simp [ind, hs, ha] at hm

def isomorphism (B : Type) [IntModule B] : Setoid (Point B) where
  r s t := Nonempty (Iso s t)
  iseqv :=
    ⟨fun s => ⟨Iso.identity s⟩, fun ⟨e⟩ => ⟨e.symm⟩,
      fun ⟨e⟩ ⟨r⟩ => ⟨e.trans r⟩⟩

abbrev Shape (B : Type) [IntModule B] := Quotient (isomorphism B)

def tag (s : Point B) : Shape B := Quotient.mk _ s

theorem tag_iff (s t : Point B) : tag s = tag t ↔ Nonempty (Iso s t) :=
  ⟨Quotient.exact (s := isomorphism B), Quotient.sound (s := isomorphism B)⟩

noncomputable def rep (r : Shape B) : Point B := Classical.choose (Quotient.exists_rep r)

theorem rep_tag (r : Shape B) : tag (rep r) = r := Classical.choose_spec (Quotient.exists_rep r)

noncomputable def order (d : Domain B) : Shape B → Nat :=
  Quotient.lift (s := isomorphism B) (fun s => d.sum (ind s.val))
    (fun _ _ ⟨e⟩ => e.order_eq d)

theorem order_tag (d : Domain B) (s : Point B) :
    order d (tag s) = d.sum (ind s.val) := rfl

noncomputable def index (d : Domain B) (r : Shape B) := d.card / order d r

theorem index_tag (d : Domain B) (s : Point B) :
    index d (tag s) = (spaces d s).card :=
  Nat.div_eq_of_eq_mul_right (order_positive d s) (lagrange d s (spaces d s))

noncomputable def below (s t : Point B) : Bool := decide (∀ a, s.val a → t.val a)

theorem below_iff (s t : Point B) : below s t = true ↔ ∀ a, s.val a → t.val a :=
  decide_eq_true_iff

theorem index_divides (d : Domain B) (s t : Point B) (le : below s t = true) :
    index d (tag t) ∣ index d (tag s) := by
  rw [index_tag, index_tag]
  have h := (below_iff s t).mp le
  exact uniform_divides _ _ (s.property.project t.property h)
    (s.property.project_add t.property h) (s.property.project_onto t.property h)

def mapsTo (e : Iso s t) (r : Shape B) (u v : Point B) : Prop :=
  tag u = r ∧ ∃ h : ∀ a, u.val a → s.val a, e.f.image u h = v

theorem homogeneous (ps : Domain (Point B)) (s t : Point B) (ht : tag s = tag t)
    (r : Shape B) :
    ps.count tag (fun u => below u s) r = ps.count tag (fun u => below u t) r := by
  obtain ⟨e⟩ := (tag_iff _ _).mp ht
  refine matching ps ps (fun u => tag u = r ∧ below u s = true)
    (fun v => tag v = r ∧ below v t = true) (mapsTo e r) ?_ ?_ ?_
  · rintro u _ ⟨hu, h, rfl⟩
    exact ⟨⟨hu, (below_iff _ _).mpr h⟩, ((tag_iff _ _).mpr ⟨e.restrict u h⟩).symm.trans hu,
      (below_iff _ _).mpr (e.f.image_le u h)⟩
  · rintro u ⟨hu, h⟩
    have le := (below_iff _ _).mp h
    exact ⟨e.f.image u le, fun _ => ⟨fun ⟨_, _, he⟩ => he, fun he => ⟨hu, le, he⟩⟩⟩
  · rintro v ⟨hv, h⟩
    have le := (below_iff _ _).mp h
    refine ⟨e.g.image v le, ?_⟩
    intro u
    constructor
    · rintro ⟨_, hu, rfl⟩
      exact e.inverse_image u hu
    · rintro rfl
      exact ⟨((tag_iff _ _).mpr ⟨e.symm.restrict v le⟩).symm.trans hv, e.g.image_le v le,
        e.symm.inverse_image v le⟩

def top (B : Type) [IntModule B] : Point B :=
  ⟨fun _ => True, ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩⟩

def join (s t : Point B) : Point B := ⟨SumMem s.val t.val, s.property.join t.property⟩

/-- No subgroup data need to be supplied. The points are actual subgroup
predicates. The type labels are their additive isomorphism classes. -/
noncomputable def model (d : Domain B) : Model (Point B) (Shape B) where
  points := points d
  shapes := quotientDomain (points d) (isomorphism B)
  tag := tag
  rep := rep
  rep_tag := rep_tag
  below := below
  top := top B
  below_top s := (below_iff _ _).mpr fun _ _ => trivial
  refl s := (below_iff _ _).mpr fun _ h => h
  join := join
  join_le s t u := by
    rw [below_iff, below_iff, below_iff]
    exact s.property.join_le_iff t.property u.property
  order := order d
  strict s t h := order_strict d s t ((below_iff _ _).mp h)
  homogeneous := homogeneous (points d)
  index := index d
  positive := by
    intro r
    obtain ⟨s, rfl⟩ := Quotient.exists_rep r
    exact (index_tag d s).symm ▸ positive (spaces d s) 0
  divides := index_divides d

noncomputable def presentation (d : Domain B) : Presentation (model d) where
  carrier := d
  spaces := spaces d
  below := below_iff
  order := order_tag d
  index s := (index_tag d s).symm

variable {A : Type} [IntModule A] {z : A}

noncomputable def allInternal (d : Domain A) := restrict (points d) (fun _ => True)

noncomputable def cyclicInternal (d : Domain A) (z : A) :=
  restrict (points d) (fun s => Cyclic z (inner s.val))

noncomputable def baseQuotient (d : Domain A) (hz : z + z = 0) :
    Domain (squareSpan_base hz).Factor :=
  quotientDomain d (squareSpan_base hz).congruence

/-- All-pairs formula on the actual finite group without any auxiliary model
hypotheses. The inner and outer labels are the two bijections of Groups.lean. -/
theorem finite_all (d : Domain A) (hz : z + z = 0) :
    let b := baseQuotient d hz
    let m := model b
    let a := (allInternal d).card
    let e := Presentation.E m
    let f := combined (inside (allInternal d)) ((presentation b).outside (canonical hz))
    f (fun _ => 1) = a + e ∧
    pairs z f = a^2 + 2 * a * e + m.shapes.sum (fun t => m.F t / m.index t * m.chainFactor t) :=
  (presentation (baseQuotient d hz)).all_count (canonical hz) (allInternal d)

theorem finite_cyclic (d : Domain A) (hz : z + z = 0) :
    let b := baseQuotient d hz
    let c := (cyclicInternal d z).card
    let f := combined (inside (cyclicInternal d z)) (cyclicExt (canonical hz) b)
    f (fun _ => 1) = c + b.card ∧
    pairs z f = c^2 + 2 * c * b.card + b.card * b.sum Model.doubleZero :=
  cyclic_count (canonical hz) hz (cyclicInternal d z) (baseQuotient d hz)

/-- Coordinate models for the square reduction. -/
instance prodModule [IntModule X] [IntModule Y] : IntModule (X × Y) where
  zero := (0, 0)
  add a b := (a.1 + b.1, a.2 + b.2)
  neg a := (-a.1, -a.2)
  sub a b := (a.1 - b.1, a.2 - b.2)
  nsmul := ⟨fun n a => (n • a.1, n • a.2)⟩
  zsmul := ⟨fun n a => (n • a.1, n • a.2)⟩
  add_zero _ := Prod.ext (AddCommMonoid.add_zero _) (AddCommMonoid.add_zero _)
  add_comm _ _ := Prod.ext (AddCommMonoid.add_comm _ _) (AddCommMonoid.add_comm _ _)
  add_assoc _ _ _ := Prod.ext (AddCommMonoid.add_assoc _ _ _) (AddCommMonoid.add_assoc _ _ _)
  neg_add_cancel _ := Prod.ext (AddCommGroup.neg_add_cancel _) (AddCommGroup.neg_add_cancel _)
  sub_eq_add_neg _ _ := Prod.ext (AddCommGroup.sub_eq_add_neg _ _) (AddCommGroup.sub_eq_add_neg _ _)
  zero_zsmul _ := Prod.ext (IntModule.zero_zsmul _) (IntModule.zero_zsmul _)
  one_zsmul _ := Prod.ext (IntModule.one_zsmul _) (IntModule.one_zsmul _)
  add_zsmul _ _ _ := Prod.ext (IntModule.add_zsmul _ _ _) (IntModule.add_zsmul _ _ _)
  zsmul_natCast_eq_nsmul _ _ := Prod.ext (IntModule.zsmul_natCast_eq_nsmul _ _)
    (IntModule.zsmul_natCast_eq_nsmul _ _)

instance piModule {ι : Type} {W : ι → Type} [∀ i, IntModule (W i)] :
    IntModule (∀ i, W i) where
  zero _ := 0
  add a b i := a i + b i
  neg a i := -a i
  sub a b i := a i - b i
  nsmul := ⟨fun n a i => n • a i⟩
  zsmul := ⟨fun n a i => n • a i⟩
  add_zero _ := funext fun _ => AddCommMonoid.add_zero _
  add_comm _ _ := funext fun _ => AddCommMonoid.add_comm _ _
  add_assoc _ _ _ := funext fun _ => AddCommMonoid.add_assoc _ _ _
  neg_add_cancel _ := funext fun _ => AddCommGroup.neg_add_cancel _
  sub_eq_add_neg _ _ := funext fun _ => AddCommGroup.sub_eq_add_neg _ _
  zero_zsmul _ := funext fun _ => IntModule.zero_zsmul _
  one_zsmul _ := funext fun _ => IntModule.one_zsmul _
  add_zsmul _ _ _ := funext fun _ => IntModule.add_zsmul _ _ _
  zsmul_natCast_eq_nsmul _ _ := funext fun _ => IntModule.zsmul_natCast_eq_nsmul _ _

def cyclicDomain (n : Nat) : Domain (Fin n) :=
  ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩

theorem card_eq_length (d : Domain X) : d.card = d.items.length := by
  unfold Domain.card Domain.sum
  induction d.items with
  | nil => rfl
  | cons a l ih => simp [ih, Nat.add_comm]

theorem cyclic_card (n : Nat) : (cyclicDomain n).card = n := by
  rw [card_eq_length]
  exact List.length_finRange

noncomputable def prodDomain (d : Domain X) (e : Domain Y) : Domain (X × Y) :=
  enumerate (d.items.flatMap (fun x => e.items.map (fun y => (x,y)))) (by
    rintro ⟨x, y⟩
    exact List.mem_flatMap.mpr ⟨x, d.complete _, List.mem_map.mpr ⟨y, e.complete _, rfl⟩⟩)

theorem product_sum (d : Domain X) (e : Domain Y) (a : Domain (X × Y))
    (f : X × Y → Nat) : a.sum f = d.sum fun x => e.sum fun y => f (x,y) := by
  rw [a.split d Prod.fst]
  apply d.congr
  intro x
  rw [a.split e Prod.snd]
  apply e.congr
  intro y
  refine Eq.trans ?_ (a.single (x,y) f)
  apply a.congr
  rintro ⟨u,v⟩
  simp only [Prod.mk.injEq]
  by_cases hu : u = x <;> by_cases hv : v = y <;> simp [Ne.symm, *]

theorem product_card (d : Domain X) (e : Domain Y) (a : Domain (X × Y)) :
    a.card = d.card * e.card := by
  rw [Domain.card, product_sum d e, d.const]
  rfl

theorem fin_smul (n : Nat) [NeZero n] (a b : Nat) :
    a • Fin.ofNat n b = Fin.ofNat n (a*b) := by
  induction a with
  | zero => rw [NatModule.zero_nsmul, Nat.zero_mul, Fin.ofNat_zero]
  | succ a ih =>
    rw [NatModule.add_one_nsmul, ih, Nat.succ_mul]
    exact Fin.ext (Nat.add_mod _ _ _).symm

theorem fin_one (n : Nat) [NeZero n] (a : Nat) : a • (1 : Fin n) = Fin.ofNat n a := by
  rw [show (1 : Fin n) = Fin.ofNat n 1 by rfl, fin_smul, Nat.mul_one]

theorem fin_zero_iff (n : Nat) [NeZero n] (a : Nat) :
    Fin.ofNat n a = 0 ↔ n ∣ a := by
  rw [Fin.ext_iff, Fin.val_ofNat, Fin.val_zero]
  exact ⟨Nat.dvd_of_mod_eq_zero, Nat.mod_eq_zero_of_dvd⟩

theorem period_reduce {n : Nat} {a : A} (h : n • a = 0) (k : Nat) :
    (k % n) • a = k • a := by
  conv => rhs; rw [← Nat.mod_add_div k n]
  rw [NatModule.add_nsmul, Nat.mul_comm n, NatModule.mul_nsmul, h,
    NatModule.nsmul_zero, AddCommMonoid.add_zero]

theorem finite_add {n : Nat} [NeZero n] {a : A} (h : n • a = 0) (x y : Fin n) :
    (x+y).val • a = x.val • a + y.val • a := by
  rw [Fin.val_add, period_reduce h, NatModule.add_nsmul]

variable {k : Nat} [NeZero k]

def half (k : Nat) [NeZero k] : Fin (2*k) := Fin.ofNat (2*k) k

theorem half_val (k : Nat) [NeZero k] : (half k).val = k := by
  have := NeZero.ne k
  exact Nat.mod_eq_of_lt (by omega)

theorem half_nonzero (k : Nat) [NeZero k] : half k ≠ 0 := by
  intro h
  have := half_val k
  rw [h, Fin.val_zero] at this
  exact NeZero.ne k this.symm

theorem half_double (k : Nat) [NeZero k] : half k + half k = 0 := by
  apply Fin.ext
  rw [Fin.val_add, half_val, ← Nat.two_mul, Nat.mod_self, Fin.val_zero]

theorem two_remainders {j : Nat} (hj : j < 2*k) : k ∣ j ↔ j = 0 ∨ j = k := by
  constructor
  · intro h
    by_cases hlt : j < k
    · exact .inl (Nat.eq_zero_of_dvd_of_lt h hlt)
    · have hsub := Nat.dvd_sub h (Nat.dvd_refl k)
      have := Nat.eq_zero_of_dvd_of_lt hsub (by omega)
      exact .inr (by omega)
  · rintro (rfl | rfl)
    · exact Nat.dvd_zero _
    · exact Nat.dvd_refl _

theorem half_cases (x : Fin (2*k)) : x+x = 0 ↔ x = 0 ∨ x = half k := by
  constructor
  · intro h
    have hh := congrArg Fin.val h
    rw [Fin.val_add, Fin.val_zero, ← Nat.two_mul] at hh
    have hd := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
      (Nat.dvd_of_mod_eq_zero hh)
    rw [Fin.ext_iff, Fin.ext_iff, Fin.val_zero, half_val]
    exact (two_remainders x.isLt).mp hd
  · rintro (rfl | rfl)
    · exact AddCommMonoid.add_zero _
    · exact half_double k

omit [NeZero k] in
theorem scalar_half {a : A} (h : a+a=0) {b : A} (he : k • b = a) :
    (2*k) • b = 0 := by
  rw [NatModule.mul_nsmul, he, NatModule.add_one_nsmul, NatModule.one_nsmul, h]

def shear (k : Nat) [NeZero k] (b : A) (x : A × Fin (2*k)) : A × Fin (2*k) :=
  (x.1 - x.2.val • b, x.2)

theorem shear_bijective (b : A) :
    Function.Injective (shear k b) ∧ Function.Surjective (shear k b) := by
  constructor
  · rintro ⟨a,i⟩ ⟨c,j⟩ he
    simp only [shear, Prod.mk.injEq] at he
    obtain ⟨h, rfl⟩ := he
    have : a = c := by grind -abstractProof
    rw [this]
  · rintro ⟨a,i⟩
    refine ⟨(a + i.val • b, i), ?_⟩
    simp [shear, AddCommGroup.add_sub_cancel]

theorem shear_add {b : A} (h : (2*k) • b = 0) (x y : A × Fin (2*k)) :
    shear k b (x+y) = shear k b x + shear k b y := by
  apply Prod.ext
  · change x.1 + y.1 - (x.2+y.2).val • b = (x.1 - x.2.val • b) + (y.1 - y.2.val • b)
    rw [finite_add h]
    grind -abstractProof
  · rfl

theorem shear_square {a b : A} (he : k • b = a) :
    shear k b (a, half k) = (0, half k) := by
  simp [shear, half_val, he, AddCommGroup.sub_self]

def halve (a : Fin (2*k)) := Fin.ofNat k a.val

theorem halve_zero (a : Fin (2*k)) : halve a = 0 ↔ a = 0 ∨ a = half k := by
  rw [halve, fin_zero_iff, two_remainders a.isLt, Fin.ext_iff, Fin.ext_iff, Fin.val_zero, half_val]

theorem halve_add (a b : Fin (2*k)) : halve (a+b) = halve a + halve b := by
  apply Fin.ext
  rw [halve, halve, halve, Fin.val_add, Fin.val_ofNat, Fin.val_add, Fin.val_ofNat,
    Fin.val_ofNat, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left k 2), Nat.add_mod]

theorem halve_onto (a : Fin k) : ∃ b : Fin (2*k), halve b = a := by
  exact ⟨⟨a.val, by omega⟩, Fin.ofNat_val_eq_self a⟩

/-- The only obstruction to removing the other coordinates of z is solving
k b = a. The next lemma supplies b for the shortest supported coordinate. -/
def reduced {a b : A} (h : a+a=0) (he : k • b = a) :
    Projection (a, half k) (A × Fin k) where
  map x := (x.1 - x.2.val • b, halve x.2)
  plus x y := Prod.ext (congrArg (@Prod.fst A (Fin (2*k))) (shear_add (scalar_half h he) x y))
    (halve_add x.2 y.2)
  surj := by
    rintro ⟨x, j⟩
    obtain ⟨i, rfl⟩ := halve_onto j
    exact ⟨(x + i.val • b, i), Prod.ext AddCommGroup.add_sub_cancel rfl⟩
  kernel := by
    rintro ⟨x, j⟩
    change (x - j.val • b, halve j) = (0,0) ↔
      (x, j) = (0,0) ∨ (x, j) = (a, half k)
    simp only [Prod.mk.injEq, halve_zero, AddCommGroup.sub_eq_zero_iff]
    constructor
    · rintro ⟨hx, rfl | rfl⟩
      · exact .inl ⟨by rw [hx, Fin.val_zero, NatModule.zero_nsmul], rfl⟩
      · exact .inr ⟨by rw [hx, half_val, he], rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by rw [Fin.val_zero, NatModule.zero_nsmul], .inl rfl⟩
      · exact ⟨by rw [half_val, he], .inr rfl⟩

omit [NeZero k] in
theorem supports_root {m : Nat} [NeZero m] (x : Fin (2*m)) (hx : x+x = 0)
    (h : x ≠ 0 → k ∣ m) : ∃ b, k • b = x := by
  by_cases he : x = 0
  · exact ⟨0, (NatModule.nsmul_zero k).trans he.symm⟩
  obtain ⟨d, hd⟩ := h he
  refine ⟨Fin.ofNat (2*m) d, ?_⟩
  rw [fin_smul, ← hd]
  exact (Or.resolve_left ((half_cases x).mp hx) he).symm

theorem shortest_root {ι : Type} (e : ι → Nat) (j : Nat)
    (x : ∀ i, Fin (2*2^(e i))) (hx : x+x=0) (hs : ∀ i, x i ≠ 0 → j ≤ e i) :
    ∃ b, (2^j) • b = x := by
  have h (i : ι) : ∃ b, (2^j) • b = x i :=
    supports_root (x i) (congrFun hx i) (fun h => Nat.pow_dvd_pow _ (hs i h))
  exact ⟨fun i => Classical.choose (h i), funext fun i => Classical.choose_spec (h i)⟩

/-- Fin (2 * 2^j) is replaced by Fin (2^j). Coordinates of smaller
exponent are allowed when their entries in the distinguished square vanish.
An additional direct factor can be left fixed. -/
noncomputable def shortest {ι : Type} (e : ι → Nat) (j : Nat)
    (x : ∀ i, Fin (2*2^(e i))) (hx : x+x=0) (hs : ∀ i, x i ≠ 0 → j ≤ e i) (R : Type)
    [IntModule R] :
    Projection (((0 : R), x), half (2^j)) ((R × (∀ i, Fin (2*2^(e i)))) × Fin (2^j)) :=
  reduced (Prod.ext (AddCommMonoid.zero_add _) hx)
    (b := ((0 : R), Classical.choose (shortest_root e j x hx hs)))
    (Prod.ext (NatModule.nsmul_zero _) (Classical.choose_spec (shortest_root e j x hx hs)))

namespace TwoFactors

def long (k : Nat) [NeZero k] :
    Projection ((0 : Fin 2), half k) (Fin 2 × Fin k) where
  map x := (x.1, halve x.2)
  surj := by
    rintro ⟨u, v⟩
    obtain ⟨w, hw⟩ := halve_onto v
    exact ⟨(u,w), Prod.ext rfl hw⟩
  plus x y := Prod.ext rfl (halve_add x.2 y.2)
  kernel := by
    rintro ⟨x, j⟩
    change (x, halve j) = (0,0) ↔ (x,j) = (0,0) ∨ (x,j) = (0,half k)
    rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, halve_zero]
    exact and_or_left

theorem bit (u : Fin 2) : u = 0 ∨ u = 1 := by omega

def short (a : A) (h : a+a=0) : Projection ((1 : Fin 2),a) A where
  map x := x.2 - x.1.val • a
  surj x := ⟨(0,x), by
    change x - (0 : Fin 2).val • a = x
    rw [Fin.val_zero, NatModule.zero_nsmul]
    grind -abstractProof⟩
  plus := by
    rintro ⟨x, u⟩ ⟨y, v⟩
    have hh : 2 • a = 0 := by rw [NatModule.add_one_nsmul, NatModule.one_nsmul, h]
    change u + v - (x+y).val • a = (u - x.val • a) + (v - y.val • a)
    rw [finite_add hh]
    grind -abstractProof
  kernel := by
    rintro ⟨x, u⟩
    change u - x.val • a = 0 ↔ (x,u) = (0,0) ∨ (x,u) = (1,a)
    rcases bit x with rfl | rfl
    · simp [AddCommGroup.sub_eq_zero_iff, NatModule.zero_nsmul]
    · simp [AddCommGroup.sub_eq_zero_iff, NatModule.one_nsmul]

theorem three_squares (z : Fin 2 × Fin (2*k)) (hz : z+z=0) (hn : z ≠ 0) :
    z = (0, half k) ∨ z = (1,0) ∨ z = (1,half k) := by
  obtain ⟨u,v⟩ := z
  have hv : v+v=0 := congrArg Prod.snd hz
  have he := (half_cases v).mp hv
  change (u,v) ≠ (0,0) at hn
  rcases bit u with rfl | rfl <;> rcases he with rfl | rfl <;> simp_all

/-- The long square has a half, so no additive automorphism carries it to
a short square. The two short squares are equivalent by a shear. -/
theorem long_even (h : 2 ∣ k) :
    ∃ x : Fin 2 × Fin (2*k), x+x=(0,half k) := by
  obtain ⟨d, hd⟩ := h
  refine ⟨(0, Fin.ofNat _ d), Prod.ext (AddCommMonoid.add_zero _) ?_⟩
  change Fin.ofNat (2*k) d + Fin.ofNat (2*k) d = half k
  have he := fin_smul (2*k) 2 d
  rw [NatModule.add_one_nsmul, NatModule.one_nsmul, ← hd] at he
  exact he

theorem short_not_even (a : A) (x : Fin 2 × A) : x+x ≠ (1,a) := by
  intro h
  have hx : x.1+x.1=1 := congrArg Prod.fst h
  omega

theorem different_orbits (h : 2 ∣ k) (f : (Fin 2 × Fin (2*k)) → Fin 2 × Fin (2*k))
    (hf : ∀ a b, f (a+b) = f a + f b) (u : Fin (2*k)) :
    f (0, half k) ≠ (1,u) := by
  obtain ⟨x,hx⟩ := long_even h
  rw [← hx, hf]
  exact short_not_even u _

def toggle (a : A) (x : Fin 2 × A) : Fin 2 × A := (x.1, x.2 - x.1.val • a)

theorem toggle_iso (a : A) (h : a+a=0) :
    Function.Injective (toggle a) ∧ Function.Surjective (toggle a) ∧
    (∀ x y, toggle a (x+y) = toggle a x + toggle a y) ∧ toggle a (1,a) = (1,0) := by
  have hc : ∀ x, toggle a (toggle a x) = x := by
    rintro ⟨u,b⟩
    rcases bit u with rfl | rfl <;>
      simp [toggle, NatModule.zero_nsmul, NatModule.one_nsmul] <;> grind -abstractProof
  exact ⟨fun x y e => (hc x).symm.trans ((congrArg (toggle a) e).trans (hc y)),
    fun x => ⟨_, hc x⟩, fun x y => Prod.ext rfl ((short a h).plus x y),
    by simp [toggle, NatModule.one_nsmul, AddCommGroup.sub_self]⟩

def ab (k : Nat) [NeZero k] : Fin 2 × Fin (2*k) := (1,1)
def diag (k : Nat) [NeZero k] (i : Nat) : Fin 2 × Fin k := (Fin.ofNat 2 i, Fin.ofNat k i)

theorem ab_image (k : Nat) [NeZero k] (i : Nat) :
    (long k).map (i • ab k) = diag k i := by
  change (i • (1 : Fin 2), halve (i • (1 : Fin (2*k)))) = _
  rw [fin_one, fin_one]
  exact Prod.ext rfl (Fin.ext (Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left k 2)))

theorem ab_half (h : 2 ∣ k) : k • ab k = (0,half k) := by
  change (k • (1 : Fin 2), k • (1 : Fin (2*k))) = _
  rw [fin_one, fin_one, (fin_zero_iff _ _).mpr h]
  rfl

theorem ab_order (h : 2 ∣ k) (i : Nat) :
    (long k).map (i • ab k) = 0 ↔ k ∣ i := by
  rw [ab_image]
  change (Fin.ofNat 2 i, Fin.ofNat k i) = (0,0) ↔ _
  rw [Prod.mk.injEq, fin_zero_iff, fin_zero_iff]
  exact ⟨And.right, fun he => ⟨Nat.dvd_trans h he, he⟩⟩

theorem ab_labels (h : 2 ∣ k) (i j : Nat) :
    generated ((0 : Fin 2), half k) (i • ab k, true) =
    generated ((0 : Fin 2), half k) (j • ab k, true) ↔ i % k = j % k := by
  have hz : ((0 : Fin 2), half k) + (0,half k) = 0 :=
    Prod.ext (AddCommMonoid.zero_add _) (half_double k)
  rw [← (long k).point_map hz, ← (long k).point_map hz, (long k).point_eq_iff,
    ab_image, ab_image, diag, diag, Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff, Fin.val_ofNat,
    Fin.val_ofNat, Fin.val_ofNat, Fin.val_ofNat]
  exact ⟨And.right, fun e => ⟨by rw [← Nat.mod_mod_of_dvd i h, e, Nat.mod_mod_of_dvd _ h], e⟩⟩

theorem repeated (h : 2 ∣ k) (j : Fin k) (i : Fin (2*k)) :
    generated ((0 : Fin 2), half k) (i.val • ab k, true) =
    generated ((0 : Fin 2), half k) (j.val • ab k, true) ↔
      i.val = j.val ∨ i.val = j.val + k := by
  rw [ab_labels h, Nat.mod_eq_of_lt j.isLt]
  by_cases hi : i.val < k
  · rw [Nat.mod_eq_of_lt hi]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem omitted (h : 2 ∣ k) (j : Fin k) (u : Fin 2) (hu : u ≠ Fin.ofNat 2 j.val) (i : Nat) :
    (long k).point (u,j) ≠ generated ((0 : Fin 2), half k) (i • ab k, true) := by
  have hz : ((0 : Fin 2), half k) + (0,half k) = 0 :=
    Prod.ext (AddCommMonoid.zero_add _) (half_double k)
  rw [← (long k).point_map hz, Ne, (long k).point_eq_iff, ab_image, diag, Prod.mk.injEq]
  rintro ⟨rfl, rfl⟩
  exact hu (Fin.ext (Nat.mod_mod_of_dvd i h).symm)

end TwoFactors
end Dicyclic.Types

end
section -- PSOS

/-!
Arithmetic of the PSOS test, taking the group-theoretic counts as inputs.
In the even case one order already witnesses the obstruction. In the odd
case the three rows of counts are indexed by divisors d of n. Primality
is unnecessary in the arithmetic step for the number of lines.
-/

namespace Dicyclic.PSOS

/-- Cancel 2 from a multiple of an odd number without factoring it. -/
theorem cancel_two {a b : Nat} (h : 1 + 2*a ∣ 2*b) : 1 + 2*a ∣ b := by
  have hd := Nat.dvd_mul_right_of_dvd h a
  apply (Nat.dvd_add_iff_left hd).mpr
  rw [show b + 2*b*a = (1 + 2*a)*b by grind]
  exact Nat.dvd_mul_right _ _

theorem cancel_twos (t : Nat) {a b : Nat} (h : 1 + 2*a ∣ 2^t*b) : 1 + 2*a ∣ b := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    apply ih
    apply cancel_two
    rw [Nat.pow_succ, Nat.mul_comm (2^t), Nat.mul_assoc] at h
    exact h

/-- With n = 2^m l, the proposed count for order 2^(m+1) cannot divide
the group order. The argument works even without assuming l is odd. -/
theorem even_obstruction (m l k : Nat) (hl : 0 < l) (hk : 0 < k) :
    ¬ (1 + 2*l*k ∣ 2^(m+2)*l) := by
  rw [Nat.mul_assoc 2 l k]
  intro h
  have hle := Nat.le_of_dvd hl (cancel_twos (m+2) h)
  have := Nat.le_mul_of_pos_right l hk
  omega

/-- All three divisibility conditions for a given d. -/
def rows (n d a : Nat) : Prop :=
  a ∣ 4*n ∧ a ∣ 4*n ∧ n/d*a ∣ 4*n

theorem rows_iff {n d : Nat} (hn : 0 < n) (hd : d ∣ n) (a : Nat) :
    rows n d a ↔ a ∣ 4*d := by
  have hq : 0 < n/d := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
  have hprod : n/d * (4*d) = 4*n := by
    rw [Nat.mul_left_comm, Nat.div_mul_cancel hd]
  constructor
  · intro h
    apply Nat.dvd_of_mul_dvd_mul_left hq
    rw [hprod]
    exact h.2.2
  · intro h
    have h1 : a ∣ 4*n := Nat.dvd_trans h (Nat.mul_dvd_mul_left _ hd)
    refine ⟨h1, h1, ?_⟩
    exact hprod ▸ Nat.mul_dvd_mul_left (n/d) h

def allRows (n : Nat) (a : Nat → Nat) : Prop :=
  ∀ d, d ∣ n → rows n d (a d)

theorem odd_reduction {n : Nat} (hn : 0 < n) (a : Nat → Nat) :
    allRows n a ↔ ∀ d, d ∣ n → a d ∣ 4*d :=
  ⟨fun h d hd => (rows_iff hn hd _).mp (h d hd),
   fun h d hd => (rows_iff hn hd _).mpr (h d hd)⟩

theorem one_or_four {n : Nat} (hn : 0 < n) (a : Nat → Nat)
    (h : ∀ d, d ∣ n → a d = 1 ∨ a d = 4) : allRows n a := by
  apply (odd_reduction hn a).mpr
  intro d hd
  rcases h d hd with e | e
  · rw [e]
    exact Nat.one_dvd _
  · rw [e]
    exact Nat.dvd_mul_right _ _

/-- Geometric sum 1 + p + ... + p^(r−1), with the empty sum at rank zero. -/
def lines (p : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => 1 + p * lines p r

theorem geometric (p r : Nat) (hp : 1 ≤ p) :
    p^r = 1 + (p-1) * lines p r := by
  induction r with
  | zero => simp [lines]
  | succ r ih =>
    rw [Nat.pow_succ, ih, lines, Nat.mul_add, Nat.mul_one,
      ← Nat.add_assoc, Nat.add_sub_of_le hp]
    grind

theorem lines_mono (p i j : Nat) (h : i ≤ j) : lines p i ≤ lines p j := by
  induction j generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    cases i with
    | zero => exact Nat.zero_le _
    | succ i =>
      rw [lines, lines]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (ih i (by omega))) _

/-- Complete arithmetic test for the line count. -/
theorem rank_test {p r : Nat} (hp : 3 ≤ p) (hr : 1 ≤ r) :
    lines p r ∣ 4*p ↔ r = 1 ∨ p = 3 ∧ r = 2 := by
  constructor
  · intro hd
    by_cases h1 : r = 1
    · exact Or.inl h1
    by_cases h2 : r = 2
    · subst r
      simp [lines] at hd
      have h4 : 1 + p ∣ 4 := by
        apply (Nat.dvd_add_iff_left hd).mpr
        rw [show 4 + 4*p = (1+p)*4 by grind]
        exact Nat.dvd_mul_right _ _
      have hle := Nat.le_of_dvd (by decide : 0 < 4) h4
      omega
    have hle := Nat.le_of_dvd (by omega : 0 < 4*p) hd
    have h3 := lines_mono p 3 r (by omega)
    have hp2 := Nat.mul_le_mul_left p hp
    simp [lines, Nat.mul_add] at h3
    omega
  · rintro (rfl | ⟨rfl, rfl⟩)
    · simp [lines]
    · decide

theorem rank_necessary {n p r : Nat} {a : Nat → Nat} (hn : 0 < n)
    (h : allRows n a) (hd : p ∣ n) (hp : 3 ≤ p) (hr : 1 ≤ r)
    (count : a p = lines p r) : r = 1 ∨ p = 3 ∧ r = 2 := by
  apply (rank_test hp hr).mp
  rw [← count]
  exact (odd_reduction hn a).mp h p hd

theorem obstruction_36 : ¬ 13 ∣ 36 := by decide

theorem obstruction_100 : ¬ 6 ∣ 100 := by decide

/-- A histogram passes when every positive entry divides the group order. -/
def passes (order : Nat) (count : Nat → Nat) :=
  ∀ q, 0 < count q → count q ∣ order

theorem even_fails {m l k : Nat} {count : Nat → Nat} (hl : 0 < l) (hk : 0 < k)
    (at_sylow : count (2^(m+1)) = 1 + 2*l*k) :
    ¬ passes (4*(2^m*l)) count := by
  intro h
  have hd := h _ (at_sylow.symm ▸ (by omega : 0 < 1 + 2*l*k))
  rw [at_sylow] at hd
  apply even_obstruction m l k hl hk
  rw [Nat.pow_add]
  rw [show 2^m * 2^2 * l = 4*(2^m*l) by grind]
  exact hd

/-- Identification of the histogram by its three rows, supplied by the
subgroup parametrization when n is odd. -/
structure Histogram (n : Nat) (a count : Nat → Nat) : Prop where
  positive : ∀ d, d ∣ n → 0 < a d
  row₁ : ∀ d, d ∣ n → count d = a d
  row₂ : ∀ d, d ∣ n → count (2*d) = a d
  row₄ : ∀ d, d ∣ n → count (4*d) = n/d*a d
  support : ∀ q, 0 < count q → ∃ d, d ∣ n ∧ (q = d ∨ q = 2*d ∨ q = 4*d)

variable {n : Nat} {a count : Nat → Nat}

theorem Histogram.criterion (tab : Histogram n a count) (hn : 0 < n) :
    passes (4*n) count ↔ allRows n a := by
  constructor
  · intro h d hd
    have hq : 0 < n/d := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
    unfold rows
    rw [← tab.row₄ d hd, ← tab.row₁ d hd]
    have h1 := h d (by rw [tab.row₁ d hd]; exact tab.positive d hd)
    exact ⟨h1, h1, h _ (by rw [tab.row₄ d hd]; exact Nat.mul_pos hq (tab.positive d hd))⟩
  · intro h q hq
    obtain ⟨d, hd, rfl | rfl | rfl⟩ := tab.support q hq
    · rw [tab.row₁ q hd]
      exact (h q hd).1
    · rw [tab.row₂ d hd]
      exact (h d hd).2.1
    · rw [tab.row₄ d hd]
      exact (h d hd).2.2

theorem Histogram.reduction (tab : Histogram n a count) (hn : 0 < n) :
    passes (4*n) count ↔ ∀ d, d ∣ n → a d ∣ 4*d :=
  (tab.criterion hn).trans (odd_reduction hn a)

theorem Histogram.sufficient (tab : Histogram n a count) (hn : 0 < n)
    (h : ∀ d, d ∣ n → a d = 1 ∨ a d = 4) : passes (4*n) count :=
  (tab.criterion hn).mpr (one_or_four hn a h)

theorem Histogram.rank (tab : Histogram n a count) (hn : 0 < n)
    (h : passes (4*n) count) {p r : Nat} (hd : p ∣ n) (hp : 3 ≤ p) (hr : 1 ≤ r)
    (lines_count : a p = lines p r) : r = 1 ∨ p = 3 ∧ r = 2 :=
  rank_necessary hn ((tab.criterion hn).mp h) hd hp hr lines_count

theorem Histogram.thirteen (tab : Histogram n a count) (hn : 0 < n)
    (hd : 9 ∣ n) (h9 : a 9 = 13) : ¬ passes (4*n) count := by
  intro h
  have hdvd := (tab.reduction hn).mp h 9 hd
  rw [h9] at hdvd
  exact obstruction_36 hdvd

theorem counterexample {f : Nat → Nat} (h5 : f 5 = 6) : ¬ passes 100 f := by
  intro h
  have hd := h 5 (by rw [h5]; decide)
  rw [h5] at hd
  exact obstruction_100 hd

end Dicyclic.PSOS

end
section -- OrderTypes

/-!
Subgroup orders for the inversion extension. We use only the ambient
element enumerations. In particular the subgroup families, cosets and
the order histogram are constructed from their defining predicates.
-/
namespace Dicyclic.OrderTypes

open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.PSOS
open scoped Classical
noncomputable section

variable {X Y : Type}

def sz (d : Domain X) (p : X → Prop) : Nat := d.sum (ind p)

theorem sz_pos {d : Domain X} {p : X → Prop} (x : X) (h : p x) : 0 < sz d p := by
  have hh : ∀ y, (if x = y then 1 else 0) ≤ ind p y := by
    intro y
    by_cases he : x = y
    · subst y
      simp [ind, h]
    · simp [he]
  have hs := mono d hh
  rw [d.single x (fun _ => 1)] at hs
  exact hs

theorem sz_full (d : Domain X) : sz d (fun _ => True) = d.card := by
  apply d.congr
  intro x
  simp [ind]

theorem sz_one (d : Domain X) (x : X) : sz d (fun y => y = x) = 1 := by
  refine Eq.trans ?_ (d.single x (fun _ => 1))
  apply d.congr
  intro y
  by_cases h : x = y
  · subst y
    simp [ind]
  · simp [ind, h, Ne.symm h]

theorem sz_mono {d : Domain X} {p q : X → Prop} (h : ∀ x, p x → q x) :
    sz d p ≤ sz d q := by
  apply mono
  intro x
  by_cases hp : p x
  · simp [ind, hp, h _ hp]
  · simp [ind, hp]

theorem eq_of_incl {d : Domain X} {p q : X → Prop} (h : ∀ x, p x → q x)
    (e : sz d p = sz d q) : p = q := by
  have le : ∀ x, ind p x ≤ ind q x := by
    intro x
    by_cases hp : p x
    · simp [ind, hp, h _ hp]
    · simp [ind, hp]
  funext x
  have hh := eq_of_sum d le e x
  by_cases hp : p x <;> by_cases hq : q x <;> simp [ind, hp, hq] at hh ⊢

theorem sz_iff {d : Domain X} {p : X → Prop} : 0 < sz d p ↔ ∃ x, p x := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have e : ind p = fun _ => 0 := by
      funext x
      exact ite_eq_right (fun hx => hn ⟨x, hx⟩)
    unfold sz at h
    rw [e, d.const, Nat.mul_zero] at h
    omega
  · rintro ⟨x, hx⟩
    exact sz_pos x hx

theorem sz_union {d : Domain X} {p q : X → Prop} (h : ∀ x, p x → ¬ q x) :
    sz d (fun x => p x ∨ q x) = sz d p + sz d q := by
  unfold sz
  rw [← d.add]
  apply d.congr
  intro x
  by_cases hp : p x
  · simp [ind, hp, h x hp]
  · simp [ind, hp]

theorem sz_unique {d : Domain X} {p : X → Prop} (x : X) (hx : p x)
    (hu : ∀ y, p y → y = x) : sz d p = 1 := by
  rw [show p = (fun y => y = x) from funext fun y =>
    propext ⟨hu y, fun h => h.symm ▸ hx⟩]
  exact sz_one _ _

/-- Count a selected source by the exact size of its fibers. -/
theorem sum_fibers (d : Domain X) (e : Domain Y) (f : X → Y) (p : X → Prop)
    (w : Y → Nat) (hw : ∀ y, sz d (fun x => p x ∧ f x = y) = w y) :
    sz d p = e.sum w := by
  unfold sz
  rw [d.split e f]
  apply e.congr
  intro y
  rw [← hw y]
  apply d.congr
  intro x
  by_cases h : f x = y <;> simp [h, ind]

theorem uniform_fibers (d : Domain X) (e : Domain Y) (f : X → Y)
    (p : X → Prop) (q : Y → Prop) (k : Nat)
    (image : ∀ x, p x → q (f x))
    (hw : ∀ y, q y → sz d (fun x => p x ∧ f x = y) = k) :
    sz d p = k * sz e q := by
  unfold sz
  rw [← e.mulLeft]
  apply sum_fibers d e f p
  intro y
  by_cases hy : q y
  · simp [ind, hy, hw y hy]
  · have hh : ind (fun x => p x ∧ f x = y) = fun _ => 0 := by
      funext x
      apply ite_eq_right
      rintro ⟨hx, rfl⟩
      exact hy (image _ hx)
    simp only [sz, hh, d.const, Nat.mul_zero, ind, hy, ite_false]

theorem match_sel (d : Domain X) (e : Domain Y) {p : X → Prop} {q : Y → Prop}
    (rel : X → Y → Prop)
    (hs : ∀ x y, rel x y → p x ∧ q y)
    (hl : ∀ x, p x → ∃ y, ∀ z, rel x z ↔ y = z)
    (hr : ∀ y, q y → ∃ x, ∀ z, rel z y ↔ x = z) : sz d p = sz e q :=
  matching d e p q rel hs hl hr

variable {A B : Type} [IntModule A] [IntModule B] {z : A}

def size (D : Domain A) (s : Point A) := sz D s.val
def k (D : Domain A) (q : Nat) := sz (points D) (fun s => size D s = q)

theorem size_pos (D : Domain A) (s : Point A) : 0 < size D s :=
  sz_pos _ s.property.zero

theorem size_dvd (D : Domain A) (s : Point A) : size D s ∣ D.card :=
  ⟨_, lagrange D s (spaces D s)⟩

theorem space_size (D : Domain A) (s : Point A) : (spaces D s).card = D.card / size D s := by
  rw [lagrange D s (spaces D s)]
  exact (Nat.mul_div_cancel_left _ (size_pos D s)).symm

theorem k_dvd {D : Domain A} {q : Nat} (h : 0 < k D q) : q ∣ D.card := by
  obtain ⟨s, rfl⟩ := sz_iff.mp h
  exact size_dvd _ _

def doubleDom (D : Domain A) : Domain (A × Bool) :=
  enumerate ((D.items.map (fun x => (x, false))) ++ (D.items.map (fun x => (x, true)))) (by
    rintro ⟨x, b⟩
    cases b <;> simp [D.complete x])

def groups (D : Domain A) (z : A) :=
  restrict (predicates (doubleDom D)) (Sub z)

def order (D : Domain A) (H : A × Bool → Prop) :=
  sz D (fun x => H (x,false)) + sz D (fun x => H (x,true))

def counts (D : Domain A) (z : A) (q : Nat) :=
  sz (groups D z) (fun H => order D H.val = q)

omit [IntModule A] in
theorem order_card (D : Domain A) (H : A × Bool → Prop) :
    order D H = sz (doubleDom D) H := by
  let d := doubleDom D
  have side (b : Bool) : sz D (fun x => H (x,b)) = sz d (fun g => H g ∧ g.2 = b) := by
    refine match_sel D d (fun x g => H (x,b) ∧ (x,b) = g) ?_ ?_ ?_
    · rintro x _ ⟨h, rfl⟩
      exact ⟨h, h, rfl⟩
    · intro x h
      exact ⟨(x,b), fun g => and_iff_right h⟩
    · rintro ⟨x,c⟩ ⟨h, rfl⟩
      exact ⟨x, fun y => by simp; grind -abstractProof⟩
  rw [order, side, side, ← sz_union (fun g h k => by simp [h.2] at k)]
  apply congrArg (sz d)
  funext g
  cases h : g.2 <;> simp

omit [IntModule A] in
theorem group_order (D : Domain A) : (doubleDom D).card = 2 * D.card := by
  simpa only [order, sz_full, Nat.two_mul] using
    (order_card D (fun _ => True)).symm

theorem inner_order (D : Domain A) (s : Point A) : order D (inner s.val) = size D s := by
  unfold order
  have h : ind (fun x => inner s.val (x,true)) = (fun _ => 0) := by
    funext x
    simp [inner, ind]
  unfold sz
  rw [h, D.const, Nat.mul_zero, Nat.add_zero]
  rfl

theorem outer_order (D : Domain A) (s : Point A) (a : A) :
    order D (outer s.val a) = 2 * size D s := by
  rw [order, Nat.two_mul]
  apply congrArg (_ + ·)
  refine Eq.trans ?_ (D.translate (ind s.val) (-a))
  apply D.congr
  intro x
  simp [ind, outer, AddCommGroup.sub_eq_add_neg]

theorem proj_fiber (D : Domain A) (p : Projection z B) (hz : z ≠ 0) (b : B) :
    sz D (fun x => p.map x = b) = 2 := by
  obtain ⟨a, rfl⟩ := p.surj b
  have e : (fun x => p.map x = p.map a) = fun x => x = a ∨ x = a+z := by
    funext x
    have h := (p.kernel (x-a))
    rw [p.map_minus] at h
    simp only [squareSpan] at h
    grind -abstractProof
  rw [e, sz_union (by intro x h; subst x; grind -abstractProof), sz_one, sz_one]

theorem pre_card (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0)
    (s : B → Prop) : sz D (p.pre s) = 2 * sz E s := by
  apply uniform_fibers D E p.map _ _ _ (fun _ h => h)
  intro b hb
  have e : (fun x => s (p.map x) ∧ p.map x = b) = fun x => p.map x = b := by
    funext x
    exact propext ⟨And.right, fun h => ⟨by rwa [h], h⟩⟩
  rw [e, proj_fiber D p hz]

theorem quotient_card (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0) :
    D.card = 2 * E.card := by
  rw [← sz_full D, ← sz_full E]
  exact pre_card D E p hz (fun _ => True)

theorem label_order (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0)
    (s : Point B) (q : Space s) : order D (p.extLabel s.property q) = 4 * size E s := by
  refine Quotient.inductionOn q ?_
  intro b
  obtain ⟨a, rfl⟩ := p.surj b
  change order D (p.label s.val (p.map a)) = _
  rw [p.label_map, outer_order D ⟨_, p.pre_base s.property⟩ a]
  change 2 * sz D (p.pre s.val) = _
  rw [pre_card D E p hz]
  unfold size
  omega


def flag (p : Prop) : Nat := if p then 1 else 0

@[simp] theorem flag_true {p : Prop} (hp : p) : flag p = 1 := ite_eq_left hp
@[simp] theorem flag_false {p : Prop} (hp : ¬p) : flag p = 0 := ite_eq_right hp

theorem single_flag (D : Domain X) (x : X) (w : X → Nat) :
    D.sum (fun y => flag (x = y) * w y) = w x := by
  refine Eq.trans ?_ (D.single x w)
  apply D.congr
  intro y
  by_cases h : x = y <;> simp [h]

theorem zero_all (D : Domain X) {w : X → Nat} (h : ∀ x, w x = 0) : D.sum w = 0 := by
  rw [show w = (fun _ => 0) from funext h, D.const, Nat.mul_zero]

/-- Sum over a disjoint union of fibers using any bijective parametrization. -/
theorem sum_labels {Z : Type} {V : Y → Type}
    (d : Domain X) (e : Domain Y) (r : ∀ y, Domain (V y)) (g : Domain Z)
    (f : Sum X (Sigma V) → Z) (hi : Function.Injective f) (hs : Function.Surjective f)
    (w : Z → Nat) :
    g.sum w = d.sum (fun x => w (f (.inl x))) +
      e.sum (fun y => (r y).sum (fun v => w (f (.inr ⟨y,v⟩)))) := by
  let c := fun j z => flag (f j = z) * w z
  have one (j) : g.sum (c j) = w (f j) := single_flag g _ _
  have coll (z : Z) : d.sum (fun x => c (.inl x) z) +
      e.sum (fun y => (r y).sum (fun v => c (.inr ⟨y,v⟩) z)) = w z := by
    obtain ⟨x | ⟨y,v⟩, rfl⟩ := hs z
    · have h1 : d.sum (fun u => c (.inl u) (f (.inl x))) = w (f (.inl x)) := by
        refine Eq.trans ?_ (single_flag d x (fun _ => w (f (.inl x))))
        apply d.congr
        intro u
        by_cases h : x = u
        · subst u
          simp [c]
        · have hne : f (.inl u) ≠ f (.inl x) := fun j => h (Sum.inl.inj (hi j)).symm
          simp [c, h, hne]
      rw [h1]
      apply Nat.add_eq_left.mpr
      apply zero_all
      intro y
      apply zero_all
      intro v
      have hne : f (.inr ⟨y,v⟩) ≠ f (.inl x) := fun j => nomatch hi j
      simp [c, hne]
    · have h0 : d.sum (fun u => c (.inl u) (f (.inr ⟨y,v⟩))) = 0 := by
        apply zero_all
        intro x
        have hne : f (.inl x) ≠ f (.inr ⟨y,v⟩) := fun j => nomatch hi j
        simp [c, hne]
      rw [h0, Nat.zero_add]
      refine Eq.trans ?_ (single_flag e y (fun _ => w (f (.inr ⟨y,v⟩))))
      apply e.congr
      intro t
      by_cases h : y = t
      · subst t
        rw [flag_true rfl, Nat.one_mul]
        refine Eq.trans ?_ (single_flag (r y) v (fun _ => w (f (.inr ⟨y,v⟩))))
        apply (r y).congr
        intro u
        by_cases hv : v = u
        · subst u
          simp [c]
        · have hne : f (.inr ⟨y,u⟩) ≠ f (.inr ⟨y,v⟩) := by
            intro eq
            have hh := hi eq
            cases hh
            exact hv rfl
          simp [c, hv, hne]
      · rw [flag_false h, Nat.zero_mul]
        apply zero_all
        intro u
        have hne : f (.inr ⟨t,u⟩) ≠ f (.inr ⟨y,v⟩) := by
          intro eq
          have hh := hi eq
          cases hh
          exact h rfl
        simp [c, hne]
  conv => rhs; simp only [← one]
  rw [d.swap g]
  have swap2 (y : Y) :
      (r y).sum (fun v => g.sum (c (.inr ⟨y,v⟩))) =
      g.sum (fun z => (r y).sum (fun v => c (.inr ⟨y,v⟩) z)) := (r y).swap g _
  simp only [swap2]
  rw [e.swap g, ← g.add]
  exact g.congr fun z => (coll z).symm

/-- Count subgroups of G, each exactly once. -/
theorem count_split (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (q : Nat) :
    counts D z q = k D q + (points E).sum
      (fun s => E.card / size E s * flag (4 * size E s = q)) := by
  let f : Sum (Point A) (Sigma (Space (B := B))) → {H // Sub z H} :=
    fun l => match l with
    | .inl u => ⟨inner u.val, inner_sub z u.property⟩
    | .inr ⟨s,r⟩ => ⟨p.extLabel s.property r, ((p.extLabel_range _).mpr ⟨_, _, r, rfl⟩).1⟩
  have hi : Function.Injective f := by
    rintro (u | ⟨s,x⟩) (v | ⟨t,y⟩) h
    · exact congrArg Sum.inl (Subtype.ext (inner_eq_iff.mp (congrArg Subtype.val h)))
    · exact (distinct_ext p _ t y (congrArg Subtype.val h)).elim
    · exact (distinct_ext p _ s x (congrArg Subtype.val h).symm).elim
    · have hh : p.extLabel s.property x = p.extLabel t.property y := congrArg Subtype.val h
      have he : s = t := Subtype.ext (p.extLabel_base x y hh)
      subst t
      rw [(p.extLabel_injective s.property x y).mp hh]
  have hs : Function.Surjective f := by
    rintro ⟨H,h⟩
    obtain ⟨u | ⟨s,x⟩, rfl⟩ := (all_range p H).mp h
    · exact ⟨.inl u.val, rfl⟩
    · exact ⟨.inr ⟨s,x⟩, rfl⟩
  unfold counts sz
  rw [sum_labels (points D) (points E) (spaces E) (groups D z) f hi hs]
  congr 1
  · apply (points D).congr
    intro x
    simp [ind, f, inner_order D x]
  · apply (points E).congr
    intro s
    rw [← space_size, ← Domain.const]
    apply (spaces E s).congr
    intro r
    by_cases h : 4 * size E s = q <;> simp [ind, f, label_order D E p hz s r, flag, h]

theorem count_order (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (q : Nat) :
    counts D z q = k D q + if 4 ∣ q then E.card / (q/4) * k E (q/4) else 0 := by
  rw [count_split D E p hz]
  apply congrArg (k D q + ·)
  by_cases h : 4 ∣ q
  · rw [ite_eq_left h, k, sz, ← Domain.mulLeft]
    apply (points E).congr
    intro s
    by_cases hq : size E s = q/4
    · have e := Nat.div_mul_cancel h
      have e' : 4*(q/4)=q := by omega
      simp [hq, e', ind]
    · have ne : 4 * size E s ≠ q := by omega
      simp [ne, hq, ind]
  · rw [ite_eq_right h]
    apply zero_all
    intro s
    have ne : 4 * size E s ≠ q := fun he => h ⟨_, he.symm⟩
    simp [ne]


/-! Elementary facts on finite modules used below. -/
theorem sz_inj (d : Domain X) (e : Domain Y) (f : X → Y) (p : X → Prop)
    (hi : ∀ x y, p x → p y → f x = f y → x = y) :
    sz d p = sz e (fun y => ∃ x, p x ∧ f x = y) := by
  refine match_sel d e (fun x y => p x ∧ f x = y) ?_ ?_ ?_
  · exact fun x _ h => ⟨h.1, x, h⟩
  · exact fun x hx => ⟨f x, fun _ => and_iff_right hx⟩
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨x, fun y => ⟨fun h => hi x y hx h.1 h.2.symm, ?_⟩⟩
    rintro rfl
    exact ⟨hx,rfl⟩

theorem sz_le (d : Domain X) (p : X → Prop) : sz d p ≤ d.card := by
  rw [← sz_full]
  exact sz_mono fun _ _ => trivial

theorem le_of_inj (d : Domain X) (e : Domain Y) (f : X → Y) (hi : Function.Injective f) :
    d.card ≤ e.card := by
  rw [← sz_full d, sz_inj d e f _ (fun _ _ _ _ h => hi h)]
  exact sz_le _ _

def finDom (n : Nat) : Domain (Fin n) :=
  ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩

theorem fin_card (n : Nat) : (finDom n).card = n := by
  change ((List.finRange n).map (Function.const _ 1)).sum = _
  rw [List.map_const, List.sum_replicate_nat, List.length_finRange, Nat.mul_one]

def top (A : Type) [IntModule A] : Point A :=
  ⟨fun _ => True, ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩⟩

def bot (A : Type) [IntModule A] : Point A :=
  ⟨fun x => x = 0, ⟨rfl, by rintro a b rfl rfl; grind -abstractProof, by rintro a rfl; grind -abstractProof⟩⟩

theorem top_size (D : Domain A) : size D (top A) = D.card := sz_full D
theorem bot_size (D : Domain A) : size D (bot A) = 1 := sz_one _ _

theorem least {f : Nat → Prop} (a : Nat) (ha : f a) :
    ∃ m, f m ∧ ∀ n, f n → m ≤ n := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h : ∃ n, n < a ∧ f n
    · obtain ⟨n,hn,hf⟩ := h
      exact ih n hn hf
    · exact ⟨a,ha, fun n hf => Nat.le_of_not_gt (fun hn => h ⟨n,hn,hf⟩)⟩

def IsOrd (x : A) (m : Nat) := 0 < m ∧ ∀ t : Nat, t • x = 0 ↔ m ∣ t

theorem smul_diff {x : A} {i j : Nat} (hij : i ≤ j) (he : i • x = j • x) :
    (j-i) • x = 0 := by
  have h : (j-i) • x + i • x = i • x := by
    rw [← NatModule.add_nsmul, Nat.sub_add_cancel hij, he]
  grind -abstractProof

theorem has_order (D : Domain A) (x : A) : ∃ m : Nat, IsOrd x m := by
  have ex : ∃ t : Nat, 0 < t ∧ t • x = 0 := by
    apply Classical.byContradiction
    intro no
    let f : Fin (D.card+1) → A := fun i => i.val • x
    have hf : Function.Injective f := by
      intro i j e
      apply Fin.ext
      rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
      · exact (no ⟨_, Nat.sub_pos_of_lt lt, smul_diff (Nat.le_of_lt lt) e⟩).elim
      · exact eq
      · exact (no ⟨_, Nat.sub_pos_of_lt gt, smul_diff (Nat.le_of_lt gt) e.symm⟩).elim
    have h := le_of_inj (finDom _) D f hf
    rw [fin_card] at h
    omega
  obtain ⟨a,ha⟩ := ex
  obtain ⟨m,⟨hm,hx⟩,hmin⟩ := least (f := fun n : Nat => 0 < n ∧ n • x = 0) a ha
  refine ⟨m,hm,fun t => ⟨?_,?_⟩⟩
  · intro ht
    apply Nat.dvd_of_mod_eq_zero
    have hr : (t%m) • x = 0 := by
      have e := congrArg (fun k : Nat => k • x) (Nat.mod_add_div t m)
      change (t%m + m*(t/m)) • x = t • x at e
      rw [NatModule.add_nsmul, Nat.mul_comm m, NatModule.mul_nsmul, hx, NatModule.nsmul_zero,
        AddCommMonoid.add_zero, ht] at e
      exact e
    by_cases h0 : 0 < t%m
    · exact (Nat.not_le.mpr (Nat.mod_lt _ hm) (hmin _ ⟨h0,hr⟩)).elim
    · omega
  · rintro ⟨k, rfl⟩
    rw [Nat.mul_comm, NatModule.mul_nsmul, hx, NatModule.nsmul_zero]

variable {x : A} {m : Nat}

theorem IsOrd.kill (h : IsOrd x m) : m • x = 0 :=
  (h.2 _).mpr (Nat.dvd_refl _)

theorem IsOrd.residue (h : IsOrd x m) (t : Nat) : (t%m) • x = t • x := by
  have e : (t%m + m*(t/m)) • x = t • x := congrArg (fun k : Nat => k • x) (Nat.mod_add_div t m)
  rw [NatModule.add_nsmul, Nat.mul_comm m, NatModule.mul_nsmul, h.kill, NatModule.nsmul_zero,
      AddCommMonoid.add_zero] at e
  exact e

def cyc (x y : A) := ∃ i : Nat, i • x = y

theorem IsOrd.cyclic (h : IsOrd x m) : Base (cyc x) where
  zero := ⟨0,NatModule.zero_nsmul _⟩
  plus := by
    rintro a b ⟨i,rfl⟩ ⟨j,rfl⟩
    exact ⟨i+j,NatModule.add_nsmul _ _ _⟩
  neg := by
    rintro a ⟨i,rfl⟩
    refine ⟨m-i%m, ?_⟩
    have e : (m-i%m) • x + i • x = 0 := by
      conv => lhs; rhs; rw [← h.residue i]
      rw [← NatModule.add_nsmul, Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt i h.1)), h.kill]
    grind -abstractProof

def cycPt (D : Domain A) (x : A) : Point A :=
  ⟨cyc x, (has_order D x).elim (fun _ h => h.cyclic)⟩

theorem self_cyc (x : A) : cyc x x := ⟨1,NatModule.one_nsmul _⟩

theorem IsOrd.injective (h : IsOrd x m) {i j : Nat} (hi : i < m) (hj : j < m)
    (e : i • x = j • x) : i = j := by
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · have hd := (h.2 _).mp (smul_diff (Nat.le_of_lt lt) e)
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) hd
    omega
  · exact eq
  · have hd := (h.2 _).mp (smul_diff (Nat.le_of_lt gt) e.symm)
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt gt) hd
    omega

theorem IsOrd.card (h : IsOrd x m) (D : Domain A) : sz D (cyc x) = m := by
  let f : Fin m → A := fun i => i.val • x
  have hi : Function.Injective f := by
    intro i j e
    exact Fin.ext (h.injective i.isLt j.isLt e)
  have he := sz_inj (finDom m) D f (fun _ => True) (fun _ _ _ _ e => hi e)
  rw [sz_full, fin_card] at he
  refine Eq.trans ?_ he.symm
  apply congrArg (sz D)
  funext y
  apply propext
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,Nat.mod_lt i h.1⟩,trivial,h.residue i⟩
  · rintro ⟨i,_,rfl⟩
    exact ⟨i.val,rfl⟩

theorem size_sub {s t : Point A} (D : Domain A) (h : ∀ a, s.val a → t.val a) :
    size D t = size D s * sz (spaces D s) (fun q => ∃ a, t.val a ∧ s.property.coset a = q) := by
  apply uniform_fibers D (spaces D s) s.property.coset _ _ _ (fun a ha => ⟨a,ha,rfl⟩)
  rintro q ⟨b,hb,rfl⟩
  have e : (fun a => t.val a ∧ s.property.coset a = s.property.coset b) =
      (fun a => s.property.coset a = s.property.coset b) := by
    funext a
    apply propext
    refine ⟨And.right, fun he => ⟨?_,he⟩⟩
    simpa only [AddCommGroup.sub_add_cancel] using
      t.property.plus (h _ ((s.property.coset_eq_iff _ _).mp he)) hb
  rw [e]
  exact fiber_card D s _

theorem ord_dvd (D : Domain A) (s : Point A) (hx : s.val x) (h : IsOrd x m) :
    m ∣ size D s := by
  have hi : ∀ a, (cycPt D x).val a → s.val a := by
    rintro _ ⟨i,rfl⟩
    exact s.property.nat_mem _ hx
  have hh := size_sub D hi
  rw [show size D (cycPt D x) = m from h.card D] at hh
  exact ⟨_,hh⟩

theorem killed (D : Domain A) (s : Point A) (hx : s.val x) : size D s • x = 0 := by
  obtain ⟨m,h⟩ := has_order D x
  exact (h.2 _).mpr (ord_dvd D s hx h)

theorem all_killed (D : Domain A) (x : A) : D.card • x = 0 := by
  rw [← top_size]
  exact killed D (top A) trivial


theorem IsOrd.nonzero (h : IsOrd x m) (hm : 1 < m) : x ≠ 0 := by
  intro hz
  have hd := (h.2 1).mp (by rw [NatModule.one_nsmul,hz])
  exact Nat.not_le.mpr hm (Nat.le_of_dvd (by decide) hd)

theorem IsOrd.gt_one (h : IsOrd x m) (hx : x ≠ 0) : 1 < m := by
  have h0 := h.1
  by_cases he : m = 1
  · have hz := h.kill
    rw [he, NatModule.one_nsmul] at hz
    contradiction
  · omega

theorem IsOrd.factor (h : IsOrd x m) {a b : Nat} (he : m = a*b) : IsOrd (a • x) b := by
  have ha : 0 < a := Nat.pos_of_dvd_of_pos ⟨b, he⟩ h.1
  refine ⟨Nat.pos_of_dvd_of_pos ⟨a, by rw [he, Nat.mul_comm]⟩ h.1, fun t => ?_⟩
  rw [← NatModule.mul_nsmul, h.2, he, Nat.mul_comm t, Nat.mul_dvd_mul_iff_left ha]

theorem smul_coset (s : Point A) (r : Nat) (x : A) :
    s.property.coset (r • x) = r • s.property.coset x := by
  induction r with
  | zero => rw [NatModule.zero_nsmul, NatModule.zero_nsmul]; rfl
  | succ r ih =>
    rw [NatModule.add_one_nsmul, NatModule.add_one_nsmul, ← ih]
    rfl

theorem coset_zero_of_mem (s : Point A) (x : A) (h : s.val x) : s.property.coset x = 0 :=
  (zero_iff s x).mpr h

theorem lifted_kill (s : Point A) (r : Nat) (x : A) :
    r • s.property.coset x = 0 ↔ s.val (r • x) := by
  rw [← smul_coset, zero_iff]

theorem pull_size (D : Domain A) (s : Point A) (u : Point (Space s)) :
    sz D (fun x => u.val (s.property.coset x)) = size D s * size (spaces D s) u := by
  apply uniform_fibers D (spaces D s) s.property.coset _ _ _ (fun _ hx => hx)
  intro b hb
  have he : (fun x => u.val (s.property.coset x) ∧ s.property.coset x = b) =
      (fun x => s.property.coset x = b) := by
    funext x
    exact propext ⟨And.right, fun h => ⟨by rw [h]; exact hb,h⟩⟩
  rw [he]
  exact fiber_card D s _

def pull (s : Point A) (u : Point (Space s)) : Point A :=
  ⟨fun x => u.val (s.property.coset x),
    ⟨u.property.zero, fun hx hy => u.property.plus hx hy, fun hx => u.property.neg hx⟩⟩

def Prime (p : Nat) := 1 < p ∧ ∀ a, a ∣ p → a = 1 ∨ a = p

theorem prime_factor {n : Nat} (hn : 1 < n) : ∃ p, Prime p ∧ p ∣ n := by
  obtain ⟨p,⟨hp,hd⟩,hmin⟩ := least (f := fun a => 1 < a ∧ a ∣ n) n ⟨hn,Nat.dvd_refl _⟩
  refine ⟨p,⟨hp,fun a ha => ?_⟩,hd⟩
  have hl := Nat.le_of_dvd (by omega) ha
  have hp' := Nat.pos_of_dvd_of_pos ha (by omega)
  by_cases h : 1 < a
  · exact Or.inr (Nat.le_antisymm hl (hmin a ⟨h,Nat.dvd_trans ha hd⟩))
  · omega

theorem Prime.coprime {p r : Nat} (hp : Prime p) (hr : ¬ p ∣ r) : p.Coprime r := by
  rcases hp.2 _ (Nat.gcd_dvd_left p r) with h|h
  · exact h
  · exact (hr (h ▸ Nat.gcd_dvd_right p r : p ∣ r)).elim

theorem prime_two : Prime 2 := by
  refine ⟨by decide, ?_⟩
  intro a h
  have hp := Nat.pos_of_dvd_of_pos h (by decide)
  have hl := Nat.le_of_dvd (by decide) h
  omega

theorem lt_factor {a b c : Nat} (ha : 1 < a) (hc : 0 < c) (he : c = a*b) : b < c := by
  have hb : 0 < b := Nat.pos_of_dvd_of_pos ⟨a, by rw [he, Nat.mul_comm]⟩ hc
  rw [he]
  simpa using Nat.mul_lt_mul_of_pos_right ha hb

theorem prime_order {p : Nat} (D : Domain A) (hp : Prime p) (hx : x ≠ 0)
    (hk : p • x = 0) : IsOrd x p := by
  obtain ⟨m,h⟩ := has_order D x
  have hm := h.gt_one hx
  rcases hp.2 m ((h.2 _).mp hk) with he|he
  · omega
  · rwa [← he]

private theorem cauchy_aux {p : Nat} (hp : Prime p) (n : Nat) :
    ∀ {Y : Type} [IntModule Y] (D : Domain Y), D.card = n → p ∣ n → ∃ y : Y, IsOrd y p := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Y inst D hn hd
    have hpos : 0 < n := hn ▸ positive D 0
    have hnp := Nat.le_of_dvd hpos hd
    have ht := hp.1
    have ex : ∃ y : Y, y ≠ 0 := by
      apply Classical.byContradiction
      intro no
      have e : (fun _ : Y => True) = (fun y => y = 0) := by
        funext y
        exact propext ⟨fun _ => Classical.byContradiction (fun hy => no ⟨y,hy⟩),fun _ => trivial⟩
      have hh : D.card = 1 := by rw [← sz_full, e, sz_one]
      omega
    obtain ⟨x,hx⟩ := ex
    obtain ⟨m,hm⟩ := has_order D x
    by_cases hpm : p ∣ m
    · exact ⟨_,hm.factor (Nat.div_mul_cancel hpm).symm⟩
    let s := cycPt D x
    have eq : n = m * (spaces D s).card := by
      rw [← hn, lagrange D s (spaces D s), ← hm.card D]
      rfl
    have hq : p ∣ (spaces D s).card := (hp.coprime hpm).dvd_of_dvd_mul_left (eq ▸ hd)
    obtain ⟨q,hord⟩ := ih _ (lt_factor (hm.gt_one hx) hpos eq) (spaces D s) rfl hq
    obtain ⟨a,rfl⟩ := Quotient.exists_rep q
    change IsOrd (s.property.coset a) p at hord
    have hnz : m • a ≠ 0 := by
      intro h
      apply hpm
      apply (hord.2 _).mp
      rw [← smul_coset, h]
      rfl
    have hs : s.val (p • a) := (lifted_kill s _ a).mp hord.kill
    have hk := killed D s hs
    rw [show size D s = m from hm.card D, ← NatModule.mul_nsmul, Nat.mul_comm,
      NatModule.mul_nsmul] at hk
    exact ⟨_,prime_order D hp hnz hk⟩

theorem cauchy (D : Domain A) {p : Nat} (hp : Prime p) (hd : p ∣ D.card) :
    ∃ x : A, IsOrd x p := cauchy_aux hp _ D rfl hd

private theorem existence_aux (n : Nat) :
    ∀ {Y : Type} [IntModule Y] (D : Domain Y), n ∣ D.card → ∃ s : Point Y, size D s = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Y inst D hd
    have hn := Nat.pos_of_dvd_of_pos hd (positive D 0)
    by_cases h : n = 1
    · rw [h]
      exact ⟨_, bot_size D⟩
    obtain ⟨p,hp,hdp⟩ := prime_factor (by omega : 1 < n)
    obtain ⟨x,hx⟩ := cauchy D hp (Nat.dvd_trans hdp hd)
    let s := cycPt D x
    have eq := lagrange D s (spaces D s)
    have hs : D.sum (ind s.val) = p := hx.card D
    rw [hs] at eq
    obtain ⟨b,he⟩ := hdp
    have hp' := hp.1
    have hb : b ∣ (spaces D s).card := by
      apply Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < p)
      rwa [← he, ← eq]
    obtain ⟨u,hu⟩ := ih b (lt_factor hp.1 hn he) (spaces D s) hb
    refine ⟨pull s u, ?_⟩
    change sz D (fun a => u.val (s.property.coset a)) = _
    rw [pull_size, hu, show size D s = p from hs, ← he]

theorem k_pos (D : Domain A) {q : Nat} (h : q ∣ D.card) : 0 < k D q :=
  sz_iff.mpr (existence_aux q D h)


theorem zero_coprime {d e : Nat} (D : Domain A) (hd : d • x = 0) (he : e • x = 0)
    (h : d.Coprime e) : x = 0 := by
  obtain ⟨r,hr⟩ := has_order D x
  have hdv := (hr.2 d).mp hd
  have he' := (hr.2 e).mp he
  have hone := Nat.dvd_gcd hdv he'
  rw [h.gcd_eq_one] at hone
  simpa only [NatModule.one_nsmul] using (hr.2 _).mpr hone

theorem unique_hall (D : Domain A) {d l : Nat} (h : D.card = d*l)
    (hc : d.Coprime l) : k D d = 1 := by
  obtain ⟨t,ht⟩ := sz_iff.mp (k_pos D (show d ∣ D.card from ⟨_,h⟩))
  apply sz_unique t ht
  intro s hs
  have hh : (spaces D t).card = l := by
    rw [space_size, ht, h, Nat.mul_div_cancel_left _ (ht ▸ size_pos D t)]
  apply Subtype.ext
  refine eq_of_incl (d := D) ?_ (hs.trans ht.symm)
  intro a ha
  apply (zero_iff t _).mp
  apply zero_coprime (spaces D t) (d := d) (e := l) _ _ hc
  · rw [← smul_coset, ← hs, killed D s ha]
    rfl
  · rw [← hh]
    exact all_killed _ _

theorem two_part {n : Nat} (hn : 0 < n) : ∃ r l : Nat, n = 2^r*l ∧ ¬ 2 ∣ l := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : 2 ∣ n
    · obtain ⟨b,hb⟩ := he
      obtain ⟨r,l,h,hlo⟩ := ih b (by omega) (by omega)
      exact ⟨r+1,l,by rw [hb,h,Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc],hlo⟩
    · exact ⟨0,n,by simp,he⟩

theorem even_count (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) {t l : Nat} (he : E.card = 2^(t+1)*l) (hl : ¬ 2 ∣ l) :
    counts D z (2^(t+2)) = 1 + 2*l*k E (2^t) := by
  have hd : D.card = 2^(t+2)*l := by
    rw [quotient_card D E p hz, he, Nat.pow_succ _ (t+1)]
    ac_rfl
  have hq := unique_hall D hd ((prime_two.coprime hl).pow_left _)
  have h4 : 2^(t+2) = 4*2^t := by rw [Nat.pow_add,Nat.mul_comm]
  have h2 : E.card = 2*l*2^t := by rw [he, Nat.pow_succ]; ac_rfl
  rw [count_order D E p hz, hq, h4, ite_eq_left (Nat.dvd_mul_right 4 (2^t)),
    Nat.mul_div_cancel_left _ (by decide), h2, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]

theorem even_excluded (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (he : 2 ∣ E.card) : ¬ passes (doubleDom D).card (counts D z) := by
  obtain ⟨r,l,h,hl⟩ := two_part (positive E 0)
  cases r with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul] at h
    exact (hl (h ▸ he)).elim
  | succ t =>
    have hg : (doubleDom D).card = 4 * (2^(t+1)*l) := by
      rw [group_order, quotient_card D E p hz, h]; omega
    have hpos := positive E 0
    have hlp : 0 < l := Nat.pos_of_dvd_of_pos ⟨_,by rw [h,Nat.mul_comm]⟩ hpos
    have hd : 2^t ∣ E.card := by
      rw [h, Nat.pow_succ, Nat.mul_assoc]
      exact Nat.dvd_mul_right _ _
    rw [hg]
    exact even_fails hlp (k_pos E hd) (even_count D E p hz h hl)

theorem smul_sub (i : Nat) (x y : A) : i • (x-y) = i • x - i • y := by
  simp only [← IntModule.zsmul_natCast_eq_nsmul, IntModule.zsmul_sub]

theorem map_smul (p : Projection z B) (i : Nat) (x : A) : p.map (i • x) = i • p.map x := by
  induction i with
  | zero => rw [NatModule.zero_nsmul, p.map_zero, NatModule.zero_nsmul]
  | succ i ih => rw [NatModule.add_one_nsmul, p.plus, ih, NatModule.add_one_nsmul]

theorem square_order (D : Domain A) (hz : z ≠ 0) (hz2 : z+z=0) : IsOrd z 2 := by
  apply prime_order D prime_two hz
  rw [show (2 : Nat)=1+1 from rfl, NatModule.add_nsmul, NatModule.one_nsmul,hz2]

def oddPre (E : Domain B) (p : Projection z B) (s : Point B) : Point A :=
  ⟨fun x => s.val (p.map x) ∧ E.card • x = 0, by
    constructor
    · exact ⟨by rw [p.map_zero]; exact s.property.zero,NatModule.nsmul_zero _⟩
    · rintro x y ⟨hx,hx0⟩ ⟨hy,hy0⟩
      rw [p.plus, NatModule.nsmul_add, hx0, hy0, AddCommMonoid.add_zero]
      exact ⟨s.property.plus hx hy,rfl⟩
    · rintro x ⟨hx,hx0⟩
      rw [p.map_neg]
      refine ⟨s.property.neg hx,?_⟩
      have e := NatModule.nsmul_add E.card (-x) x
      rw [AddCommGroup.neg_add_cancel,hx0,AddCommMonoid.add_zero,NatModule.nsmul_zero] at e
      exact e.symm⟩

def img (p : Projection z B) (s : Point A) : Point B := ⟨_,p.image_base s.property⟩
def prept (p : Projection z B) (s : Point B) : Point A := ⟨_,p.pre_base s.property⟩

omit [IntModule B] in
theorem odd_smul (D : Domain A) (E : Domain B)
    (hz : z ≠ 0) (hz2 : z+z=0) (ho : ¬ 2 ∣ E.card) : E.card • z = z := by
  have hmod : E.card % 2 = 1 := by omega
  rw [← (square_order D hz hz2).residue E.card, hmod, NatModule.one_nsmul]

theorem odd_image (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (hz2 : z+z=0) (ho : ¬ 2 ∣ E.card) (s : Point B) :
    img p (oddPre E p s) = s := by
  apply Subtype.ext
  funext b
  apply propext
  constructor
  · rintro ⟨x,⟨hx,_⟩,rfl⟩
    exact hx
  · intro hb
    obtain ⟨x,rfl⟩ := p.surj b
    have h0 : p.map (E.card • x) = 0 := by rw [map_smul, all_killed E]
    rcases (p.kernel _).mp h0 with h|h
    · exact ⟨x,⟨hb,h⟩,rfl⟩
    · have hmap : p.map (x+z) = p.map x := by rw [p.plus, p.map_z, AddCommMonoid.add_zero]
      exact ⟨x+z,⟨hmap.symm ▸ hb, by rw [NatModule.nsmul_add, h, odd_smul D E hz hz2 ho, hz2]⟩,
        hmap⟩

theorem img_card (D : Domain A) (E : Domain B) (p : Projection z B)
    (u : Point A) (hu : ¬u.val z) : size D u = size E (img p u) := by
  apply sz_inj D E p.map
  intro x y hx hy he
  have hk := (p.kernel (x-y)).mp (by rw [p.map_minus, he, AddCommGroup.sub_self])
  rcases hk with h|h
  · grind -abstractProof
  · exact (hu (h ▸ u.property.minus hx hy)).elim

theorem odd_pre_size (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (hz2 : z+z=0) (ho : ¬ 2 ∣ E.card) (s : Point B) :
    size D (oddPre E p s) = size E s := by
  have h : ¬(oddPre E p s).val z := by
    rintro ⟨_,he⟩
    exact hz ((odd_smul D E hz hz2 ho).symm.trans he)
  rw [img_card D E p _ h, odd_image D E p hz hz2 ho]

theorem pre_size (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0)
    (s : Point B) : size D (prept p s) = 2 * size E s :=
  pre_card D E p hz s.val

theorem pre_image_eq (p : Projection z B) (s : Point B) :
    img p (prept p s) = s := Subtype.ext (p.image_pre _)

theorem even_inner (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0)
    (ho : ¬ 2 ∣ E.card) (d : Nat) : k D (2*d) = k E d := by
  apply match_sel (points D) (points E) (fun x y => size E y = d ∧ prept p y = x)
  · rintro _ y ⟨hy,rfl⟩
    exact ⟨by rw [pre_size D E p hz, hy],hy⟩
  · intro x hx
    have h : x.val z := by
      apply Classical.byContradiction
      intro hn
      have hdiv := size_dvd E (img p x)
      rw [← img_card D E p x hn, hx] at hdiv
      exact ho (Nat.dvd_trans (Nat.dvd_mul_right _ _) hdiv)
    have eq : prept p (img p x) = x := Subtype.ext (p.pre_image x.property h)
    have hs := pre_size D E p hz (img p x)
    rw [eq,hx] at hs
    refine ⟨img p x, fun y => ⟨?_,?_⟩⟩
    · rintro ⟨_,rfl⟩
      exact pre_image_eq _ _
    · rintro rfl
      exact ⟨by omega, eq⟩
  · intro y hy
    exact ⟨prept p y, fun _ => and_iff_right hy⟩


theorem odd_inner (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (hz2 : z+z=0) (ho : ¬ 2 ∣ E.card) {d : Nat} (hd : d ∣ E.card) :
    k D d = k E d := by
  apply match_sel (points D) (points E) (fun x y => size E y = d ∧ oddPre E p y = x)
  · rintro _ y ⟨hy,rfl⟩
    exact ⟨by rw [odd_pre_size D E p hz hz2 ho, hy],hy⟩
  · intro x hx
    have hkill (a : A) (ha : x.val a) : E.card • a = 0 := by
      obtain ⟨t, ht⟩ := hd
      rw [ht, Nat.mul_comm, NatModule.mul_nsmul, ← hx, killed D x ha, NatModule.nsmul_zero]
    have hn : ¬ x.val z := fun h => hz ((odd_smul D E hz hz2 ho).symm.trans (hkill z h))
    have hs : size E (img p x) = d := (img_card D E p x hn).symm.trans hx
    have eq : oddPre E p (img p x) = x := by
      symm
      apply Subtype.ext
      apply eq_of_incl (d := D)
      · intro a ha
        exact ⟨⟨a,ha,rfl⟩,hkill a ha⟩
      · exact hx.trans ((odd_pre_size D E p hz hz2 ho _).trans hs).symm
    refine ⟨img p x, fun y => ⟨?_,?_⟩⟩
    · rintro ⟨_,rfl⟩
      exact odd_image D E p hz hz2 ho _
    · rintro rfl
      exact ⟨hs,eq⟩
  · intro y hy
    exact ⟨oddPre E p y, fun _ => and_iff_right hy⟩

theorem order_divides (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) {q : Nat} (hq : 0 < counts D z q) :
    (q ∣ 2 * E.card) ∨ (4 ∣ q ∧ q/4 ∣ E.card) := by
  rw [count_order D E p hz] at hq
  by_cases h : 0 < k D q
  · exact Or.inl (quotient_card D E p hz ▸ k_dvd h)
  by_cases h4 : 4 ∣ q
  · refine Or.inr ⟨h4,k_dvd ?_⟩
    rw [ite_eq_left h4] at hq
    by_cases hx : k E (q/4) = 0
    · rw [hx, Nat.mul_zero] at hq
      omega
    · omega
  · rw [ite_eq_right h4] at hq
    omega

theorem histogram (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (hz2 : z+z=0) (ho : ¬ 2 ∣ E.card) :
    Histogram E.card (k E) (counts D z) where
  positive := fun _ hd => k_pos E hd
  row₁ := by
    intro d hd
    have h2 : ¬2 ∣ d := fun h => ho (Nat.dvd_trans h hd)
    rw [count_order D E p hz, odd_inner D E p hz hz2 ho hd,
      ite_eq_right (show ¬4 ∣ d by omega), Nat.add_zero]
  row₂ := by
    intro d hd
    have h2 : ¬2 ∣ d := fun h => ho (Nat.dvd_trans h hd)
    rw [count_order D E p hz, even_inner D E p hz ho,
      ite_eq_right (show ¬4 ∣ 2*d by omega), Nat.add_zero]
  row₄ := by
    intro d _
    have he : k D (4*d) = 0 := by
      by_cases h : k D (4*d) = 0
      · exact h
      have hd := k_dvd (by omega : 0 < k D (4*d))
      rw [quotient_card D E p hz] at hd
      have h4 := Nat.dvd_trans (Nat.dvd_mul_right _ _) hd
      omega
    rw [count_order D E p hz, he, Nat.zero_add,
      ite_eq_left (Nat.dvd_mul_right 4 d), Nat.mul_div_cancel_left _ (by decide)]
  support := by
    intro q hq
    rcases order_divides D E p hz hq with h|⟨h4,h⟩
    · by_cases he : 2 ∣ q
      · obtain ⟨d,rfl⟩ := he
        exact ⟨d, Nat.dvd_of_mul_dvd_mul_left (by decide) h, Or.inr (Or.inl rfl)⟩
      · exact ⟨q,(prime_two.coprime he).symm.dvd_of_dvd_mul_left h, Or.inl rfl⟩
    · exact ⟨q/4,h,Or.inr (Or.inr (by omega))⟩

/-- Structural divisibility test for the actual group, for either parity. -/
theorem reduction (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (hz2 : z+z=0) :
    passes (doubleDom D).card (counts D z) ↔
      (¬ 2 ∣ E.card) ∧ ∀ d, d ∣ E.card → k E d ∣ 4*d := by
  by_cases ho : 2 ∣ E.card
  · exact iff_of_false (even_excluded D E p hz ho) (fun h => h.1 ho)
  · rw [and_iff_right ho, group_order, quotient_card D E p hz,
      show 2*(2*E.card) = 4 * E.card by omega]
    exact (histogram D E p hz hz2 ho).reduction (positive E 0)


/-! Count elements of prime order and of order nine. -/
def torsion (A : Type) [IntModule A] (q : Nat) : Point A :=
  ⟨fun x => q • x = 0, by
    constructor
    · exact NatModule.nsmul_zero _
    · intro x y hx hy
      rw [NatModule.nsmul_add, hx, hy, AddCommMonoid.add_zero]
    · intro x hx
      have e := NatModule.nsmul_add q (-x) x
      rw [AddCommGroup.neg_add_cancel,hx,AddCommMonoid.add_zero,NatModule.nsmul_zero] at e
      exact e.symm⟩

def tor (D : Domain A) (q : Nat) := size D (torsion A q)

theorem sz_remove (d : Domain X) {p q : X → Prop} (h : ∀ x, q x → p x) :
    sz d p = sz d q + sz d (fun x => p x ∧ ¬ q x) := by
  have e : p = (fun x => q x ∨ (p x ∧ ¬ q x)) := by
    funext x
    apply propext
    by_cases hh : q x
    · simp [hh,h _ hh]
    · simp [hh]
  conv => lhs; rw [e]
  exact sz_union (fun _ h1 h2 => h2.2 h1)

theorem cyc_eq_of_mem (D : Domain A) (s : Point A) (hx : s.val x) (h : IsOrd x (size D s)) :
    cycPt D x = s := by
  apply Subtype.ext
  refine eq_of_incl (d := D) ?_ (h.card D)
  rintro _ ⟨i,rfl⟩
  exact s.property.nat_mem _ hx

theorem line_count (D : Domain A) {p : Nat} (hp : Prime p) :
    tor D p = 1 + (p-1) * k D p := by
  have ht := hp.1
  change sz D (fun x => p • x = 0) = _
  rw [sz_remove (q := fun x => x = 0) D (by rintro x rfl; exact NatModule.nsmul_zero _),
    sz_one]
  apply congrArg (1 + ·)
  apply uniform_fibers D (points D) (cycPt D) _ (fun s => size D s = p)
  · rintro x ⟨hx,hn⟩
    exact (prime_order D hp hn hx).card D
  · intro s hs
    have e : (fun x => (p • x = 0 ∧ x ≠ 0) ∧ cycPt D x = s) =
        (fun x => s.val x ∧ ¬x = 0) := by
      funext x
      apply propext
      constructor
      · rintro ⟨⟨_,hx⟩,rfl⟩
        exact ⟨self_cyc x,hx⟩
      · rintro ⟨hx,hn⟩
        have hk := killed D s hx
        rw [hs] at hk
        have ho := prime_order D hp hn hk
        exact ⟨⟨hk,hn⟩,cyc_eq_of_mem D s hx (hs.symm ▸ ho)⟩
    rw [e]
    have he := sz_remove D (p := s.val) (q := fun x => x = 0)
      (by rintro x rfl; exact s.property.zero)
    rw [sz_one] at he
    change sz D s.val = p at hs
    omega

theorem prime_three : Prime 3 := by
  refine ⟨by decide, ?_⟩
  intro a h
  have hp := Nat.pos_of_dvd_of_pos h (by decide)
  have hl := Nat.le_of_dvd (by decide) h
  by_cases he : a = 2
  · subst a
    omega
  · omega

def localTest (D : Domain A) := ∀ d, d ∣ D.card → k D d ∣ 4*d

theorem prime_necessary (D : Domain A) {p : Nat} (h3 : 3 ≤ p) (test : localTest D)
    (hp : Prime p) (hd : p ∣ D.card) :
    (k D p = 1 ∧ tor D p = p) ∨ (p = 3 ∧ k D p = 4 ∧ tor D p = 9) := by
  obtain ⟨x,hx⟩ := cauchy D hp hd
  have ht : p ∣ tor D p := ord_dvd D (torsion A p) hx.kill hx
  have he := line_count D hp
  have hpos := k_pos D hd
  have hp' := hp.1
  have hh : tor D p + (k D p - 1) = p * k D p := by
    rw [he, Nat.sub_mul]
    have := Nat.le_mul_of_pos_left (k D p) (by omega : 0 < p)
    omega
  have hdiv : p ∣ k D p - 1 :=
    (Nat.dvd_add_iff_right ht).mpr (by rw [hh]; exact Nat.dvd_mul_right _ _)
  have h4 : k D p ∣ 4 := by
    obtain ⟨a,ha⟩ := hdiv
    have e : k D p = 1+p*a := by omega
    have hc := Nat.dvd_mul_right_of_dvd (test p hd) a
    apply (Nat.dvd_add_iff_left hc).mpr
    rw [show 4 + 4*p*a = k D p * 4 by rw [e]; grind -abstractProof]
    exact Nat.dvd_mul_right _ _
  have hl := Nat.le_of_dvd (by decide : 0 < 4) h4
  by_cases h1 : k D p = 1
  · left
    exact ⟨h1,by rw [he,h1,Nat.mul_one]; omega⟩
  have hl' := Nat.le_of_dvd (by omega : 0 < k D p - 1) hdiv
  have h3' : p = 3 := by omega
  have h4' : k D p = 4 := by omega
  exact Or.inr ⟨h3',h4',by rw [he,h4',h3']⟩

theorem ord_nine (D : Domain A) (h : (9:Nat) • x = 0) (hn : (3:Nat) • x ≠ 0) :
    IsOrd x 9 := by
  obtain ⟨m, hm⟩ := has_order D x
  have hd := (hm.2 _).mp h
  have h3 : 3 ∣ m := by
    by_cases e : 3 ∣ m
    · exact e
    have he := ((prime_three.coprime e).symm.pow_right 2).eq_one_of_dvd hd
    exact (hn ((hm.2 _).mpr (by rw [he]; decide))).elim
  obtain ⟨a,rfl⟩ := h3
  have ha := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
    (show 3*a ∣ 3*3 from hd)
  rcases prime_three.2 a ha with e|e
  · exact (hn ((hm.2 _).mpr (by rw [e]; decide))).elim
  · subst a
    exact hm

theorem non_elementary_nine (D : Domain A) (ht : tor D 3 = 9)
    {s : Point A} (hs : size D s = 9) (hn : s ≠ torsion A 3) :
    ∃ x, s.val x ∧ (3:Nat) • x ≠ 0 := by
  apply Classical.byContradiction
  intro h
  apply hn
  apply Subtype.ext
  refine eq_of_incl (d := D) ?_ (hs.trans ht.symm)
  exact fun a ha => Classical.byContradiction (fun hz => h ⟨a,ha,hz⟩)

theorem nine_count (D : Domain A) (ht : tor D 3 = 9) :
    tor D 9 = 9 + 6 * (k D 9 - 1) := by
  let u := torsion A 3
  let q := fun s : Point A => size D s = 9
  have hh : sz (points D) (fun s => q s ∧ s ≠ u) = k D 9 - 1 := by
    have e := sz_remove (points D) (p := q) (q := fun s => s = u)
      (by rintro s rfl; exact ht)
    rw [sz_one] at e
    change _ = sz (points D) q - 1
    rw [e, Nat.add_sub_cancel_left]
  have hinc : ∀ a : A, (3:Nat) • a = 0 → (9:Nat) • a = 0 := by
    intro a ha
    rw [show (9:Nat)=3*3 from rfl,NatModule.mul_nsmul,ha,NatModule.nsmul_zero]
  change sz D (fun a => (9:Nat) • a = 0) = _
  rw [sz_remove D hinc, show sz D (fun a => (3:Nat) • a = 0) = 9 from ht, ← hh]
  apply congrArg (9 + ·)
  apply uniform_fibers D (points D) (cycPt D)
  · rintro x ⟨hx,hn⟩
    refine ⟨(ord_nine D hx hn).card D,?_⟩
    intro he
    have hx' : (cycPt D x).val x := self_cyc x
    rw [he] at hx'
    exact hn hx'
  · rintro s ⟨hs,hn⟩
    obtain ⟨x,hx,h3⟩ := non_elementary_nine D ht hs hn
    have h9 := killed D s hx
    change size D s = 9 at hs
    rw [hs] at h9
    have ho := ord_nine D h9 h3
    have he := cyc_eq_of_mem D s hx (hs.symm ▸ ho)
    have hc : (fun y => ((9:Nat) • y = 0 ∧ (3:Nat) • y ≠ 0) ∧ cycPt D y = s) =
        (fun y => s.val y ∧ ¬cyc ((3:Nat) • x) y) := by
      funext y
      apply propext
      constructor
      · rintro ⟨⟨_,hy⟩,rfl⟩
        refine ⟨self_cyc _,?_⟩
        rintro ⟨i,e⟩
        apply hy
        rw [←e,←NatModule.mul_nsmul,Nat.mul_comm 3 i,NatModule.mul_nsmul,
          ←NatModule.mul_nsmul 3 3,h9,NatModule.nsmul_zero]
      · rintro ⟨hy,ny⟩
        have h3y : (3:Nat) • y ≠ 0 := by
          intro eq
          rw [← he] at hy
          obtain ⟨i,rfl⟩ := hy
          rw [← NatModule.mul_nsmul] at eq
          have hd := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
            (show 3*3 ∣ 3*i from (ho.2 _).mp eq)
          obtain ⟨j,rfl⟩ := hd
          exact ny ⟨j,by rw [← NatModule.mul_nsmul, Nat.mul_comm]⟩
        have h9y := killed D s hy
        rw [hs] at h9y
        exact ⟨⟨h9y,h3y⟩,cyc_eq_of_mem D s hy (hs.symm ▸ ord_nine D h9y h3y)⟩
    rw [hc]
    have he' := sz_remove D (p := s.val) (q := cyc ((3:Nat) • x)) (by
      rintro _ ⟨i,rfl⟩
      exact s.property.nat_mem _ (s.property.nat_mem _ hx))
    rw [show sz D s.val = 9 from hs, (ho.factor (show 9=3*3 from rfl)).card D] at he'
    omega


/-! Cyclic factors via an element of maximal order. -/
theorem extract {p n : Nat} (hp : Prime p) (hn : 0 < n) :
    ∃ t l : Nat, n = p^t*l ∧ ¬p ∣ l := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : p ∣ n
    · obtain ⟨b,hb⟩ := he
      have hb' : 0 < b := Nat.pos_of_dvd_of_pos ⟨_,by rw [hb,Nat.mul_comm]⟩ hn
      obtain ⟨r,l,h,hlo⟩ := ih b (lt_factor hp.1 hn hb) hb'
      exact ⟨r+1,l,by rw [hb,h,Nat.pow_succ, Nat.mul_comm _ p, Nat.mul_assoc],hlo⟩
    · exact ⟨0,n,by simp,he⟩

theorem IsOrd.coprime_sum {y : A} {n : Nat} (D : Domain A) (hx : IsOrd x m)
    (hy : IsOrd y n) (hc : m.Coprime n) : IsOrd (x+y) (m*n) := by
  refine ⟨Nat.mul_pos hx.1 hy.1,fun t => ?_⟩
  rw [NatModule.nsmul_add]
  constructor
  · intro h
    have he : t • x = -(t • y) := by grind -abstractProof
    have hk : n • (t • x) = 0 := by
      rw [he, ← IntModule.zsmul_natCast_eq_nsmul n, IntModule.zsmul_neg,
        IntModule.zsmul_natCast_eq_nsmul, ← NatModule.mul_nsmul, Nat.mul_comm,
        NatModule.mul_nsmul, hy.kill, NatModule.nsmul_zero]
      grind -abstractProof
    have hm : m • (t • x) = 0 := by
      rw [← NatModule.mul_nsmul, Nat.mul_comm, NatModule.mul_nsmul, hx.kill, NatModule.nsmul_zero]
    have ht := zero_coprime D hm hk hc
    rw [ht, AddCommMonoid.zero_add] at h
    exact hc.mul_dvd_of_dvd_of_dvd ((hx.2 t).mp ht) ((hy.2 t).mp h)
  · intro h
    rw [(hx.2 t).mpr (Nat.dvd_trans (Nat.dvd_mul_right _ _) h),
      (hy.2 t).mpr (Nat.dvd_trans (Nat.dvd_mul_left _ _) h), AddCommMonoid.zero_add]

theorem power_order {p i : Nat} (D : Domain A) (hp : Prime p)
    (h : IsOrd (p^i • x) p) : IsOrd x (p^(i+1)) := by
  obtain ⟨n,hn⟩ := has_order D x
  have hp' := hp.1
  have hd : n ∣ p^(i+1) := (hn.2 _).mp (by
    rw [Nat.pow_succ, Nat.mul_comm, NatModule.mul_nsmul, h.kill])
  obtain ⟨k,hk⟩ := hd
  have he : ¬ p ∣ k := by
    rintro ⟨v,rfl⟩
    have eq : p^i = n*v := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < p)
      rw [Nat.mul_comm _ (p^i), ← Nat.pow_succ, hk]
      ac_rfl
    exact h.nonzero hp.1 ((hn.2 _).mpr ⟨_,eq⟩)
  have hc := ((hp.coprime he).symm.pow_right (i+1)).eq_one_of_dvd (show k ∣ p^(i+1) from
    ⟨n, by rw [hk, Nat.mul_comm]⟩)
  rw [hc, Nat.mul_one] at hk
  rwa [hk]

theorem largest (D : Domain A) :
    ∃ (x : A) (m : Nat), IsOrd x m ∧ ∀ (y : A) (n : Nat), IsOrd y n → n ≤ m := by
  let f := fun t => ∃ (y : A) (n : Nat), IsOrd y n ∧ t = D.card - n
  obtain ⟨r,hr⟩ := has_order D 0
  obtain ⟨a,⟨x,m,hx,he⟩,hmin⟩ := least (f := f) _ ⟨0,r,hr,rfl⟩
  refine ⟨x,m,hx,fun y n hy => ?_⟩
  have hle := hmin _ ⟨y,n,hy,rfl⟩
  have hl := sz_le D (cyc y)
  rw [hy.card] at hl
  omega

theorem maximal_kills (D : Domain A) (hx : IsOrd x m)
    (maximal : ∀ (y : A) (n : Nat), IsOrd y n → n ≤ m) (y : A) : m • y = 0 := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨n,hy⟩ := has_order D (m • y)
  obtain ⟨p,hp,hd⟩ := prime_factor (hy.gt_one hn)
  obtain ⟨a,ha⟩ := hd
  have hz := hy.factor (show n = a*p by rw [ha,Nat.mul_comm])
  obtain ⟨i,l,he,hl⟩ := extract hp hx.1
  have hs : IsOrd (p^i • (l • (a • y))) p := by
    rw [← NatModule.mul_nsmul, ← he, ← NatModule.mul_nsmul, Nat.mul_comm m a,
      NatModule.mul_nsmul]
    exact hz
  have ht := IsOrd.coprime_sum D (power_order D hp hs) (hx.factor he)
    ((hp.coprime hl).pow_left _)
  have hl' := maximal _ _ ht
  have hp' := hp.1
  rw [Nat.pow_succ, Nat.mul_comm _ p, Nat.mul_assoc, ← he] at hl'
  have hl'' := Nat.mul_lt_mul_of_pos_right hp' hx.1
  omega

def Maximal (x : A) (m : Nat) : Prop := IsOrd x m ∧ ∀ y : A, m • y = 0

theorem exponent (D : Domain A) : ∃ (x : A) (m : Nat), Maximal x m := by
  obtain ⟨x,m,hx,hm⟩ := largest D
  exact ⟨x,m,hx,maximal_kills D hx hm⟩

theorem Maximal.quotient_killed (D : Domain A) (h : Maximal x m)
    (q : Space (cycPt D x)) : m • q = 0 := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep q
  change m • (cycPt D x).property.coset a = 0
  rw [← smul_coset,h.2]
  rfl

theorem factor_criterion (hx : IsOrd x m) {d a : Nat} (he : m = d*a)
    (j : Nat) : d • (j • x) = 0 ↔ a ∣ j := by
  have hd := Nat.pos_of_dvd_of_pos ⟨a,he⟩ hx.1
  rw [← NatModule.mul_nsmul,hx.2,he,Nat.mul_dvd_mul_iff_left hd]

theorem cyc_torsion (D : Domain A) (hx : IsOrd x m) {d : Nat} (hd : d ∣ m) :
    sz D (fun y => cyc x y ∧ d • y = 0) = d := by
  obtain ⟨a,he⟩ := hd
  have ha := hx.factor (show m=a*d by rw [he,Nat.mul_comm])
  rw [show (fun y => cyc x y ∧ d • y = 0) = cyc (a • x) from ?_]
  · exact ha.card D
  funext y
  apply propext
  constructor
  · rintro ⟨⟨j,rfl⟩,hj⟩
    obtain ⟨i,rfl⟩ := (factor_criterion hx he j).mp hj
    exact ⟨i,by rw [←NatModule.mul_nsmul,Nat.mul_comm]⟩
  · rintro ⟨i,rfl⟩
    rw [←NatModule.mul_nsmul,Nat.mul_comm i a]
    exact ⟨⟨_,rfl⟩,(factor_criterion hx he _).mpr (Nat.dvd_mul_right _ _)⟩

theorem Maximal.lift (D : Domain A) (h : Maximal x m) {d : Nat} (hd : d ∣ m)
    (q : Space (cycPt D x)) (hq : d • q = 0) :
    ∃ y : A, d • y = 0 ∧ (cycPt D x).property.coset y = q := by
  let s := cycPt D x
  obtain ⟨y,rfl⟩ := Quotient.exists_rep q
  obtain ⟨j,hj⟩ := (lifted_kill s d y).mp hq
  obtain ⟨a,he⟩ := hd
  have ha : a • (j • x) = 0 := by
    rw [hj,←NatModule.mul_nsmul,Nat.mul_comm a d, ←he,h.2]
  obtain ⟨i,rfl⟩ := (factor_criterion h.1 (show m=a*d by rw [he,Nat.mul_comm]) j).mp ha
  refine ⟨y-i • x,?_,?_⟩
  · rw [smul_sub,←NatModule.mul_nsmul,hj,AddCommGroup.sub_self]
  · change s.property.coset (y-i • x) = s.property.coset y
    rw [s.property.coset_eq_iff,show y-i • x-y = -(i • x) by grind -abstractProof]
    exact s.property.neg (show cyc x (i • x) from ⟨_,rfl⟩)


def meet (s t : Point A) : Point A :=
  ⟨fun a => s.val a ∧ t.val a,
   ⟨⟨s.property.zero,t.property.zero⟩,fun a b => ⟨s.property.plus a.1 b.1,
      t.property.plus a.2 b.2⟩,fun a => ⟨s.property.neg a.1,t.property.neg a.2⟩⟩⟩

def push (s t : Point A) : Point (Space s) :=
  ⟨fun q => ∃ a, t.val a ∧ s.property.coset a = q, by
    constructor
    · exact ⟨0,t.property.zero,rfl⟩
    · rintro q r ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
      exact ⟨a+b,t.property.plus ha hb,rfl⟩
    · rintro q ⟨a,ha,rfl⟩
      exact ⟨-a,t.property.neg ha,rfl⟩⟩

theorem push_size (D : Domain A) (s t : Point A) :
    size D t = size D (meet s t) * size (spaces D s) (push s t) := by
  apply uniform_fibers D (spaces D s) s.property.coset _ _ _ (fun a ha => ⟨a,ha,rfl⟩)
  rintro q ⟨a,ha,rfl⟩
  unfold size sz
  rw [← D.translate (ind (meet s t).val) (-a)]
  apply D.congr
  intro b
  have e : t.val b ∧ s.property.coset b = s.property.coset a ↔ (meet s t).val (b + -a) := by
    rw [s.property.coset_eq_iff,←AddCommGroup.sub_eq_add_neg]
    exact ⟨fun h => ⟨h.2,t.property.minus h.1 ha⟩,
      fun h => ⟨by simpa only [AddCommGroup.sub_add_cancel] using t.property.plus h.2 ha,h.1⟩⟩
  by_cases h : t.val b ∧ s.property.coset b = s.property.coset a
  · simp [ind,h,e.mp h]
  · simp only [ind,ite_eq_right h,ite_eq_right (mt e.mpr h)]

theorem Maximal.tor_eq (D : Domain A) (h : Maximal x m) {d : Nat} (hd : d ∣ m) :
    tor D d = d * tor (spaces D (cycPt D x)) d := by
  let s := cycPt D x
  have e : push s (torsion A d) = torsion (Space s) d := by
    apply Subtype.ext
    funext q
    apply propext
    constructor
    · rintro ⟨a,ha,rfl⟩
      change d • s.property.coset a = 0
      rw [← smul_coset,show d • a = 0 from ha]
      rfl
    · exact h.lift D hd q
  unfold tor
  rw [push_size D s (torsion A d), e, show size D (meet s (torsion A d)) = d
      from cyc_torsion D h.1 hd]

theorem tor_div {r d : Nat} (D : Domain A) (hd : r ∣ d) :
    tor D r ∣ tor D d := by
  have hi : ∀ a, (torsion A r).val a → (torsion A d).val a := by
    intro a ha
    obtain ⟨i,rfl⟩ := hd
    change (r*i) • a = 0
    rw [Nat.mul_comm,NatModule.mul_nsmul,show r • a = 0 from ha,NatModule.nsmul_zero]
  exact ⟨_, size_sub D hi⟩

theorem nine_bound (D : Domain A) (test : localTest D) (ht : tor D 3 = 9) :
    tor D 9 ≤ 27 := by
  have hd : 9 ∣ D.card := ht ▸ size_dvd D (torsion A 3)
  have hdiv := test 9 hd
  have h9 := nine_count D ht
  have hd' := tor_div D (by decide : 3 ∣ 9)
  rw [ht] at hd'
  have hk := k_pos D hd
  have h3 : ¬ 3 ∣ k D 9 := by omega
  have h4 : k D 9 ∣ 4 := ((prime_three.coprime h3).symm.pow_right 2).dvd_of_dvd_mul_right hdiv
  have hl := Nat.le_of_dvd (by decide : 0 < 4) h4
  omega

theorem Maximal.prime_factor (D : Domain A) (h : Maximal x m)
    (ho : tor D 2 = 2)
    (test : localTest D) {p : Nat} (hp : Prime p)
    (hd : p ∣ (spaces D (cycPt D x)).card) :
    p = 3 ∧ 3 ∣ m ∧ tor D 3 = 9 ∧ tor (spaces D (cycPt D x)) 3 = 3 := by
  let s := cycPt D x
  let Q := spaces D s
  obtain ⟨y,hy⟩ := cauchy Q hp hd
  have hm : p ∣ m := (hy.2 _).mp (h.quotient_killed D y)
  have hd' := Nat.dvd_trans hm ((h.1.2 _).mp (all_killed D x))
  have ht : p ∣ tor Q p := ord_dvd Q (torsion _ p) hy.kill hy
  have hl := Nat.le_of_dvd (show 0 < tor Q p from size_pos Q _) ht
  have he : tor D p = p*tor Q p := h.tor_eq D hm
  have hp' := hp.1
  have hlt : p < tor D p := by
    rw [he]
    simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < tor Q p) (by omega : 0 < p)
  have h2 : p ≠ 2 := by
    intro eq
    rw [eq] at hlt
    omega
  rcases prime_necessary D (by omega : 3 ≤ p) test hp hd' with he' | ⟨rfl,_,ht'⟩
  · exact (Nat.ne_of_lt hlt he'.2.symm).elim
  · exact ⟨rfl, hm, ht',by change tor Q 3 = 3; omega⟩


theorem Maximal.index (D : Domain A) (h : Maximal x m)
    (ho : tor D 2 = 2) (test : localTest D) :
    (spaces D (cycPt D x)).card = 1 ∨
    ((spaces D (cycPt D x)).card = 3 ∧ 3 ∣ m) := by
  let s := cycPt D x
  let Q := spaces D s
  have hq : 0 < Q.card := positive Q 0
  by_cases h1 : Q.card = 1
  · exact Or.inl h1
  obtain ⟨p,hp,hd⟩ := Dicyclic.OrderTypes.prime_factor (by omega : 1 < Q.card)
  obtain ⟨rfl,hm,ht,htq⟩ := h.prime_factor D ho test hp hd
  obtain ⟨a,ha⟩ := hd
  by_cases h2 : a = 1
  · exact Or.inr ⟨by change Q.card = 3; omega,hm⟩
  obtain ⟨p,hp,hd⟩ := Dicyclic.OrderTypes.prime_factor (by omega : 1 < a)
  have hd' : p ∣ Q.card := Nat.dvd_trans hd ⟨3,by rw [ha,Nat.mul_comm]⟩
  obtain ⟨rfl,_⟩ := h.prime_factor D ho test hp hd'
  obtain ⟨b,rfl⟩ := hd
  have h9 : 9 ∣ Q.card := ⟨b,by omega⟩
  obtain ⟨t,hsize⟩ := sz_iff.mp (k_pos Q h9)
  have hinc : ∃ y, t.val y ∧ (3:Nat) • y ≠ 0 := by
    apply Classical.byContradiction
    intro no
    have le : size Q t ≤ tor Q 3 := sz_mono (d := Q) (p := t.val) (q := (torsion _ 3).val)
      (fun y hy => Classical.byContradiction fun hn => no ⟨y,hy,hn⟩)
    change tor Q 3 = 3 at htq
    omega
  obtain ⟨y,hy,hn⟩ := hinc
  have hkill := killed Q t hy
  rw [hsize] at hkill
  have h9m : 9 ∣ m := ((ord_nine Q hkill hn).2 _).mp (h.quotient_killed D y)
  have le : 9 ≤ tor Q 9 := by
    rw [← hsize]
    change size Q t ≤ size Q (torsion _ (size Q t))
    exact sz_mono (p := t.val) (q := (torsion _ (size Q t)).val)
      (fun _ hy => killed Q t hy)
  have eq : tor D 9 = 9 * tor Q 9 := h.tor_eq D h9m
  have hh := nine_bound D test ht
  omega

def cyclicOrIndexThree (D : Domain A) :=
  (∃ x : A, IsOrd x D.card) ∨
  ∃ (x : A) (m : Nat), D.card = 3*m ∧ 3 ∣ m ∧ IsOrd x m

theorem necessary (D : Domain A) (ho : tor D 2 = 2) (test : localTest D) :
    cyclicOrIndexThree D := by
  obtain ⟨x,m,hx⟩ := exponent D
  have he := lagrange D (cycPt D x) (spaces D _)
  rw [show D.sum (ind (cycPt D x).val) = m from hx.1.card D] at he
  rcases hx.index D ho test with h1|⟨h3,hm⟩
  · rw [h1,Nat.mul_one] at he
    exact Or.inl ⟨x,he.symm ▸ hx.1⟩
  · rw [h3,Nat.mul_comm] at he
    exact Or.inr ⟨x,m,he,hm,hx.1⟩

theorem full_cyclic (D : Domain A) (hx : IsOrd x D.card) (a : A) : cyc x a := by
  have e := eq_of_incl (d := D) (p := cyc x) (q := fun _ => True)
    (fun _ _ => trivial) ((hx.card D).trans (sz_full D).symm)
  rw [e]
  trivial

theorem cyclic_count (D : Domain A) (hx : IsOrd x D.card) {d : Nat} (hd : d ∣ D.card) :
    k D d = 1 := by
  have ht := cyc_torsion D hx hd
  have e : (fun a => cyc x a ∧ d • a = 0) = (torsion A d).val := by
    funext a
    exact propext (and_iff_right (full_cyclic D hx a))
  rw [e] at ht
  apply sz_unique (torsion A d) ht
  intro t he
  apply Subtype.ext
  refine eq_of_incl (d := D) ?_ (he.trans ht.symm)
  intro a ha
  change d • a = 0
  rw [← he]
  exact killed D t ha


theorem size_image_div (D : Domain A) (s t : Point A) :
    size (spaces D s) (push s t) ∣ (spaces D s).card :=
  size_dvd _ _

theorem third_index (D : Domain A) (hx : IsOrd x m) (hc : D.card = 3*m) :
    (spaces D (cycPt D x)).card = 3 := by
  rw [space_size, show size D (cycPt D x) = m from hx.card D,
    hc, Nat.mul_div_cancel _ hx.1]

theorem small_torsion (D : Domain A) (hx : IsOrd x m) (hc : D.card = 3*m) :
    tor D 3 ≤ 9 := by
  let s := cycPt D x
  let t := torsion A 3
  have hle : size (spaces D s) (push s t) ≤ 3 := by
    rw [← third_index D hx hc]
    exact sz_le _ _
  have hs : size D (meet s t) ≤ 3 := by
    by_cases h3 : 3 ∣ m
    · exact Nat.le_of_eq (cyc_torsion D hx h3)
    · have hi : ∀ a, (meet s t).val a → a = 0 := by
        rintro a ⟨⟨i,rfl⟩,ha⟩
        refine zero_coprime D (show (3:Nat) • (i • x) = 0 from ha) ?_ (prime_three.coprime h3)
        rw [←NatModule.mul_nsmul, Nat.mul_comm, NatModule.mul_nsmul, hx.kill, NatModule.nsmul_zero]
      have h := sz_mono (d := D) (q := fun a => a = 0) hi
      rw [sz_one] at h
      exact Nat.le_trans h (by decide)
  change size D t ≤ 9
  rw [push_size D s t]
  exact Nat.mul_le_mul hs hle

theorem three_count (D : Domain A) (hx : IsOrd x m) (hc : D.card = 3*m) :
    k D 3 = 1 ∨ k D 3 = 4 := by
  obtain ⟨y,hy⟩ := cauchy D prime_three (show 3 ∣ D.card from ⟨_,hc⟩)
  have hd : 3 ∣ tor D 3 := ord_dvd D (torsion A 3) hy.kill hy
  have he := line_count D prime_three
  have hle := small_torsion D hx hc
  omega

theorem inside_cyclic (D : Domain A) (hx : IsOrd x m) (t : Point A)
    (hle : ∀ a, t.val a → cyc x a) :
    t = meet (cycPt D x) (torsion A (size D t)) := by
  have hd : size D t ∣ m := by
    rw [← hx.card D]
    exact ⟨_,size_sub (s := t) (t := cycPt D x) D hle⟩
  apply Subtype.ext
  exact eq_of_incl (d := D) (p := t.val)
    (q := (meet (cycPt D x) (torsion A (size D t))).val)
    (fun _ ha => ⟨hle _ ha,killed D t ha⟩) (cyc_torsion D hx hd).symm

theorem image_one (D : Domain A) (s t : Point A)
    (h : size (spaces D s) (push s t) = 1) :
    ∀ a, t.val a → s.val a := by
  intro a ha
  have hk := killed (spaces D s) (push s t)
    (show (push s t).val (s.property.coset a) from ⟨a,ha,rfl⟩)
  rw [h,NatModule.one_nsmul] at hk
  exact (zero_iff s a).mp hk

theorem prime_to_three (D : Domain A) (hx : IsOrd x m) (hc : D.card = 3*m)
    {d : Nat} (hd : d ∣ D.card) (h3 : ¬3 ∣ d) : k D d = 1 := by
  let s := cycPt D x
  have hm : d ∣ m := (prime_three.coprime h3).symm.dvd_of_dvd_mul_left (hc ▸ hd)
  apply sz_unique (meet s (torsion A d)) (cyc_torsion D hx hm)
  intro t ht
  have hh : size (spaces D s) (push s t) = 1 := by
    have he : size (spaces D s) (push s t) ∣ 3 := by
      rw [← third_index D hx hc]
      exact size_image_div _ _ _
    rcases prime_three.2 _ he with h|h
    · exact h
    · have hh := push_size D s t
      rw [ht,h] at hh
      exact (h3 ⟨_,hh.trans (Nat.mul_comm _ _)⟩).elim
  have eq := inside_cyclic D hx t (image_one D s t hh)
  rw [ht] at eq
  exact eq

theorem contains_fixed (D : Domain A) (hx : IsOrd x m) (hc : D.card = 3*m)
    {r : Nat} {t : Point A} (ht : size D t = 3*r) :
    ∀ a, (meet (cycPt D x) (torsion A r)).val a → t.val a := by
  let s := cycPt D x
  have he : size (spaces D s) (push s t) ∣ 3 := by
    rw [← third_index D hx hc]
    exact size_image_div _ _ _
  intro a ha
  rcases prime_three.2 _ he with h|h
  · have eq := inside_cyclic D hx t (image_one D s t h)
    rw [ht] at eq
    rw [eq]
    refine ⟨ha.1,?_⟩
    change (3*r) • a = 0
    rw [NatModule.mul_nsmul,show r • a = 0 from ha.2,NatModule.nsmul_zero]
  · have hh := push_size D s t
    rw [ht,h,Nat.mul_comm _ 3] at hh
    have eq := inside_cyclic D hx (meet s t) (fun a h => h.1)
    rw [← Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hh] at eq
    have hi : (meet s t).val a := by rw [eq]; exact ha
    exact hi.2

theorem pull_push (s t : Point A) (h : ∀ a, s.val a → t.val a) :
    pull s (push s t) = t := by
  apply Subtype.ext
  funext a
  apply propext
  constructor
  · rintro ⟨b,hb,e⟩
    simpa only [AddCommGroup.sub_add_cancel] using
      t.property.plus (h _ ((s.property.coset_eq_iff _ _).mp e.symm)) hb
  · intro ha
    exact ⟨a,ha,rfl⟩

theorem push_pull (s : Point A) (u : Point (Space s)) : push s (pull s u) = u := by
  apply Subtype.ext
  funext a
  apply propext
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact hb
  · intro ha
    obtain ⟨b,rfl⟩ := Quotient.exists_rep a
    exact ⟨b,ha,rfl⟩

theorem quotient_count (D : Domain A) (s : Point A) (d : Nat)
    (hall : ∀ t, size D t = d * size D s → ∀ a, s.val a → t.val a) :
    k D (d * size D s) = k (spaces D s) d := by
  apply match_sel _ _ (fun t u => size (spaces D s) u = d ∧ pull s u = t)
  · rintro t u ⟨hu,rfl⟩
    refine ⟨?_,hu⟩
    have e : size D (pull s u) = _ := pull_size D s u
    rw [e,hu,Nat.mul_comm]
  · intro t ht
    have h := pull_push s t (hall t ht)
    have he : size D (pull s (push s t)) = _ := pull_size D s (push s t)
    rw [h,ht,Nat.mul_comm d] at he
    refine ⟨push s t, fun u => ⟨?_,?_⟩⟩
    · rintro ⟨_,rfl⟩
      exact push_pull _ _
    · rintro rfl
      exact ⟨(Nat.eq_of_mul_eq_mul_left (size_pos D s) he).symm,h⟩
  · intro u hu
    exact ⟨pull s u, fun _ => and_iff_right hu⟩

theorem index_three_counts (D : Domain A) (hx : IsOrd x m) (hc : D.card = 3*m)
    {d : Nat} (hd : d ∣ D.card) : k D d = 1 ∨ k D d = 4 := by
  by_cases h3 : 3 ∣ d
  · obtain ⟨r,rfl⟩ := h3
    rw [hc] at hd
    have hr := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hd
    obtain ⟨a,ha⟩ := hr
    let s := meet (cycPt D x) (torsion A r)
    have hs : size D s = r := cyc_torsion D hx ⟨a,ha⟩
    have he : k D (3*r) = k (spaces D s) 3 := by
      apply Eq.trans (congrArg (fun u => k D (3*u)) hs.symm)
      apply quotient_count
      rw [hs]
      exact fun t ht => contains_fixed D hx hc ht
    rw [he]
    apply three_count (spaces D s) (x := s.property.coset x) (m := a)
    · have hpos := Nat.pos_of_dvd_of_pos ⟨r,by rw [ha,Nat.mul_comm]⟩ hx.1
      refine ⟨hpos, fun t => ?_⟩
      rw [lifted_kill]
      change cyc x (t • x) ∧ r • (t • x) = 0 ↔ a ∣ t
      rw [and_iff_right (show cyc x (t • x) from ⟨t,rfl⟩), factor_criterion hx ha]
    · apply Nat.eq_of_mul_eq_mul_left (size_pos D s)
      rw [show size D s * (spaces D s).card = D.card from (lagrange _ _ _).symm, hs,hc,ha]
      ac_rfl
  · exact Or.inl (prime_to_three D hx hc hd h3)


/-! Passage from elements of prescribed orders to concrete additive models. -/
def cyclicModel (A : Type) [IntModule A] (n : Nat) : Prop :=
  ∃ f : Fin n → A, Function.Injective f ∧ Function.Surjective f ∧
    ∀ x y : Fin n, f (x+y) = f x + f y

def productModel (A : Type) [IntModule A] (n : Nat) : Prop :=
  ∃ f : Fin 3 × Fin n → A, Function.Injective f ∧ Function.Surjective f ∧
    ∀ x y : Fin 3 × Fin n, f (x.1+y.1,x.2+y.2) = f x + f y

theorem onto_of_card (d : Domain X) (e : Domain Y) (f : X → Y) (hi : Function.Injective f)
    (hc : d.card = e.card) : Function.Surjective f := by
  have he := sz_inj d e f (fun _ => True) (fun _ _ _ _ h => hi h)
  rw [sz_full, hc, ← sz_full e] at he
  have hp := eq_of_incl (d := e) (p := fun y => ∃ x, True ∧ f x = y) (q := fun _ => True)
    (fun _ _ => trivial) he.symm
  intro y
  have hy : ∃ x, True ∧ f x = y := (congrFun hp y).mpr trivial
  obtain ⟨x,_,hx⟩ := hy
  exact ⟨x,hx⟩

theorem to_cyclic (D : Domain A) (hx : IsOrd x D.card) : cyclicModel A D.card := by
  letI : NeZero D.card := ⟨Nat.ne_of_gt hx.1⟩
  let f : Fin D.card → A := fun i => i.val • x
  have hi : Function.Injective f := by
    intro i j e
    exact Fin.ext (hx.injective i.isLt j.isLt e)
  exact ⟨f,hi,onto_of_card (finDom _) D f hi (fin_card _),finite_add hx.kill⟩

theorem of_cyclic {n : Nat} (hn : 0 < n) (e : cyclicModel A n) :
    ∃ x : A, IsOrd x n := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨f,hi,_,hf⟩ := e
  have h0 : f 0 = 0 := by
    have h := hf 0 0
    rw [AddCommMonoid.zero_add] at h
    grind -abstractProof
  have hm (n' : Nat) : f (n' • (1 : Fin n)) = n' • f 1 := by
    induction n' with
    | zero => rw [NatModule.zero_nsmul,NatModule.zero_nsmul,h0]
    | succ i ih => rw [NatModule.add_one_nsmul,hf,ih,NatModule.add_one_nsmul]
  refine ⟨f 1,hn,fun t => ?_⟩
  rw [←hm, fin_one, ←fin_zero_iff, ←h0]
  exact ⟨fun h => hi h,congrArg f⟩

theorem of_product {n : Nat} (hn : 0 < n) (e : productModel A n) :
    ∃ x : A, IsOrd x n := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨f,hi,_,hf⟩ := e
  let g : Fin n → A := fun t => f (0,t)
  have hg (x y) : g (x+y) = g x + g y := by
    simpa only [g,AddCommMonoid.zero_add] using hf (0,x) (0,y)
  have h0 : g 0 = 0 := by
    have h := hg 0 0
    rw [AddCommMonoid.zero_add] at h
    grind -abstractProof
  have hm (n' : Nat) : g (n' • (1 : Fin n)) = n' • g 1 := by
    induction n' with
    | zero => rw [NatModule.zero_nsmul,NatModule.zero_nsmul,h0]
    | succ i ih => rw [NatModule.add_one_nsmul,hg,ih,NatModule.add_one_nsmul]
  refine ⟨g 1,hn,fun t => ?_⟩
  rw [←hm, fin_one, ←fin_zero_iff, ←h0]
  exact ⟨fun h => congrArg Prod.snd (hi h),congrArg g⟩

theorem to_product (D : Domain A) (hx : Maximal x m)
    (hq : (spaces D (cycPt D x)).card = 3) (hd : 3 ∣ m) : productModel A m := by
  letI : NeZero m := ⟨Nat.ne_of_gt hx.1.1⟩
  let s := cycPt D x
  obtain ⟨q,hord⟩ := cauchy (spaces D s) prime_three (show 3 ∣ (spaces D s).card from ⟨1,by
    rw [show (spaces D s).card = 3 from hq]⟩)
  obtain ⟨y,hy,hmap⟩ := hx.lift D hd q hord.kill
  have hmx (i : Nat) : s.property.coset (i • x) = 0 :=
    (zero_iff s _).mpr (show cyc x (i • x) from ⟨i,rfl⟩)
  let f : Fin 3 × Fin m → A := fun a => a.1.val • y + a.2.val • x
  have hfi (a : Fin 3 × Fin m) : s.property.coset (f a) = a.1.val • q := by
    change s.property.coset (a.1.val • y) + s.property.coset (a.2.val • x) = _
    rw [hmx,AddCommMonoid.add_zero,smul_coset,show s.property.coset y = q from hmap]
  have hi : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have he := congrArg s.property.coset h
    rw [hfi,hfi] at he
    have hac : a = c := Fin.ext (hord.injective a.isLt c.isLt he)
    subst c
    have h' : b.val • x = d.val • x := by
      change a.val • y + b.val • x = a.val • y + d.val • x at h
      grind -abstractProof
    rw [show b = d from Fin.ext (hx.1.injective b.isLt d.isLt h')]
  have hc : (prodDomain (finDom 3) (finDom m)).card = D.card := by
    rw [product_card (finDom 3) (finDom m), fin_card, fin_card, lagrange D s (spaces D s),
      show D.sum (ind s.val) = m from hx.1.card D,show (spaces D s).card = 3 from hq,Nat.mul_comm]
  refine ⟨f,hi,onto_of_card _ _ f hi hc,?_⟩
  rintro ⟨a,b⟩ ⟨c,d⟩
  simp only [f,finite_add hy a c,finite_add hx.1.kill b d]
  grind -abstractProof


theorem lift_local (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (hz2 : z+z=0) (ho : ¬2 ∣ E.card) (test : localTest E) :
    localTest D := by
  intro d hd
  rw [quotient_card D E p hz] at hd
  by_cases h2 : 2 ∣ d
  · obtain ⟨r,rfl⟩ := h2
    have hr := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd
    rw [even_inner D E p hz ho, Nat.mul_left_comm]
    exact Nat.dvd_mul_left_of_dvd (test r hr) 2
  · have hd' := (prime_two.coprime h2).symm.dvd_of_dvd_mul_left hd
    rw [odd_inner D E p hz hz2 ho hd']
    exact test d hd'

theorem two_elements (D : Domain A) (E : Domain B) (p : Projection z B)
    (hz : z ≠ 0) (ho : ¬2 ∣ E.card) : tor D 2 = 2 := by
  have h := unique_hall E (show E.card = 1*E.card by simp) (Nat.coprime_one_left _)
  have e := even_inner D E p hz ho 1
  rw [h, Nat.mul_one] at e
  rw [line_count D prime_two,e]

theorem models_of_test (D : Domain A) {n : Nat} (hn : D.card = 2*n)
    (two : tor D 2 = 2) (test : localTest D) :
    cyclicModel A (2*n) ∨ (9 ∣ n ∧ productModel A (2*n/3)) := by
  obtain ⟨x,m,hx⟩ := exponent D
  have e := lagrange D (cycPt D x) (spaces D _)
  rw [show D.sum (ind (cycPt D x).val) = m from hx.1.card D] at e
  rcases hx.index D two test with h|⟨h3,hd⟩
  · rw [h,Nat.mul_one] at e
    left
    rw [←hn]
    exact to_cyclic D (x := x) (e.symm ▸ hx.1)
  · rw [h3] at e
    right
    refine ⟨by omega,?_⟩
    rw [show 2*n/3 = m by omega]
    exact to_product D hx h3 hd

theorem test_of_models (D : Domain A) {n : Nat} (hn : D.card = 2*n)
    (h : cyclicModel A (2*n) ∨ (9 ∣ n ∧ productModel A (2*n/3))) :
    ∀ d, d ∣ D.card → k D d = 1 ∨ k D d = 4 := by
  intro d hd
  have hp := positive D 0
  rcases h with h | ⟨h9,h⟩
  · rw [←hn] at h
    obtain ⟨x,hx⟩ := of_cyclic hp h
    exact Or.inl (cyclic_count D hx hd)
  · obtain ⟨x,hx⟩ := of_product (by omega : 0 < 2*n/3) h
    exact index_three_counts D hx (by omega) hd

/-- Appendix A.1. The predicate counts all actual subgroups of the inversion
extension by their order. The two models are additive bijections from
C_(2n) or C_3 × C_(2n/3), respectively. No input on subgroup counts,
subgroup types, quotient data or classification is required. -/
theorem classification (D : Domain A) {n : Nat} (hn : D.card = 2*n)
    (hz : z ≠ 0) (hz2 : z+z=0) :
    passes (doubleDom D).card (counts D z) ↔
    (¬ 2 ∣ n) ∧ (cyclicModel A (2*n) ∨ (9 ∣ n ∧ productModel A (2*n/3))) := by
  let E := baseQuotient D hz2
  let p := canonical hz2
  have he : E.card = n := by
    have hh := quotient_card D E p hz
    omega
  rw [reduction D E p hz hz2]
  constructor
  · rintro ⟨ho,test⟩
    exact ⟨he ▸ ho, models_of_test D hn (two_elements D E p hz ho)
      (lift_local D E p hz hz2 ho test)⟩
  · rintro ⟨ho,h⟩
    have ho' : ¬2 ∣ E.card := he.symm ▸ ho
    refine ⟨ho',fun d hd => ?_⟩
    have hd' := Nat.dvd_trans hd (show E.card ∣ D.card from ⟨2,by omega⟩)
    rw [← odd_inner D E p hz hz2 ho' hd]
    rcases test_of_models D hn h d hd' with h1|h4
    · rw [h1]; exact Nat.one_dvd _
    · rw [h4]; exact Nat.dvd_mul_right _ _


/-! The local counts used in the alternative Sylow calculation. -/
theorem rank_lines (D : Domain A) {p r : Nat} (hp : Prime p) (h : tor D p = p^r) :
    k D p = lines p r := by
  have he := line_count D hp
  have hp' := hp.1
  rw [h, geometric p r (by omega)] at he
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p-1) (Nat.add_left_cancel he.symm)

theorem tor_product (D : Domain A) (E : Domain B) (q : Nat) :
    tor (prodDomain D E) q = tor D q * tor E q := by
  unfold tor size sz
  rw [product_sum D E, ← D.mulRight]
  apply D.congr
  intro a
  rw [← E.mulLeft]
  apply E.congr
  intro b
  have e : (torsion (A × B) q).val (a,b) ↔ (torsion A q).val a ∧ (torsion B q).val b :=
    Prod.mk.injEq _ _ _ _ |>.to_iff
  by_cases h : (torsion A q).val a
  · simp [ind,e,h]
  · simp [ind,e,h]

theorem tor_cyclic {n : Nat} [NeZero n] {r : Nat} (hr : r ∣ n) :
    tor (finDom n) r = r := by
  have hx : IsOrd (1 : Fin n) n := ⟨Nat.pos_of_ne_zero (NeZero.ne n),fun i => by
    rw [fin_one, fin_zero_iff]⟩
  have he := cyc_torsion (finDom n) hx hr
  have hall := full_cyclic (finDom n) (x := (1:Fin n)) (by rw [fin_card]; exact hx)
  have heq : (fun a : Fin n => cyc 1 a ∧ r • a = 0) = (torsion (Fin n) r).val :=
    funext fun a => propext (and_iff_right (hall a))
  rw [heq] at he
  exact he

theorem count_thirteen {a b : Nat} [NeZero a] [NeZero b] (ha : 9 ∣ a) (hb : 9 ∣ b) :
    k (prodDomain (finDom a) (finDom b)) 9 = 13 := by
  let D := prodDomain (finDom a) (finDom b)
  have h3 : tor D 3 = 9 := by
    unfold D
    rw [tor_product, tor_cyclic (Nat.dvd_trans (by decide : 3 ∣ 9) ha),
      tor_cyclic (Nat.dvd_trans (by decide : 3 ∣ 9) hb)]
  have h9 : tor D 9 = 81 := by unfold D; rw [tor_product, tor_cyclic ha, tor_cyclic hb]
  have he := nine_count D h3
  change k D 9 = _
  omega

theorem count_four (D : Domain A) (hx : IsOrd x m) (hc : D.card = 3*m)
    {y : A} (hy : (3:Nat) • y = 0) (ny : ¬cyc x y) {r : Nat} (hd : 3*r ∣ m) :
    k D (3*r) = 4 := by
  obtain ⟨a,ha⟩ := hd
  have hr : m = r*(3*a) := by rw [ha]; ac_rfl
  let s := meet (cycPt D x) (torsion A r)
  let Q := spaces D s
  let g := s.property.coset x
  let v := s.property.coset y
  have hs : size D s = r := cyc_torsion D hx ⟨_,hr⟩
  have he : k D (3*r) = k Q 3 := by
    apply Eq.trans (congrArg (fun u => k D (3*u)) hs.symm)
    apply quotient_count
    rw [hs]
    exact fun t ht => contains_fixed D hx hc ht
  have hg : IsOrd g (3*a) := by
    have hpos := Nat.pos_of_dvd_of_pos ⟨r,by rw [hr,Nat.mul_comm]⟩ hx.1
    refine ⟨hpos, fun t => ?_⟩
    unfold g
    rw [lifted_kill]
    change cyc x (t • x) ∧ r • (t • x) = 0 ↔ 3*a ∣ t
    rw [and_iff_right (show cyc x (t • x) from ⟨t,rfl⟩), factor_criterion hx hr]
  have hq : Q.card = 3*(3*a) := by
    apply Nat.eq_of_mul_eq_mul_left (size_pos D s)
    rw [show size D s * Q.card = D.card from (lagrange _ _ _).symm, hs,hc,hr]
    ac_rfl
  have hv : (3:Nat) • v = 0 := by
    unfold v
    rw [← smul_coset, hy]
    rfl
  have nv : ¬cyc g v := by
    rintro ⟨i,hi⟩
    apply ny
    unfold g v at hi
    rw [←smul_coset] at hi
    obtain ⟨j,hj⟩ := ((s.property.coset_eq_iff _ _).mp hi.symm).1
    exact ⟨j+i, by rw [NatModule.add_nsmul,hj]; grind -abstractProof⟩
  rw [he]
  rcases three_count Q hg hq with h1|h4
  · have ht := line_count Q prime_three
    rw [h1] at ht
    have hle := cyc_torsion Q hg (show 3 ∣ 3*a from Nat.dvd_mul_right _ _)
    have eq := eq_of_incl (d := Q) (p := fun b => cyc g b ∧ (3:Nat) • b = 0)
      (q := (torsion _ 3).val) (fun _ h => h.2) (hle.trans ht.symm)
    exact (nv (((congrFun eq v).mpr hv).1)).elim
  · exact h4

theorem prime_five : Prime 5 := by
  refine ⟨by decide,?_⟩
  intro a ha
  have hp := Nat.pos_of_dvd_of_pos ha (by decide)
  have hl := Nat.le_of_dvd (by decide) ha
  by_cases h2 : a = 2
  · subst a
    omega
  by_cases h3 : a = 3
  · subst a
    omega
  by_cases h4 : a = 4
  · subst a
    omega
  omega

/-- The nontrivial square on C₂ × C₅² gives six order-five subgroups. -/
theorem example_hundred :
    let E := prodDomain (finDom 5) (finDom 5)
    let D := prodDomain (finDom 2) E
    let z := ((1:Fin 2),(0 : Fin 5 × Fin 5))
    z ≠ 0 ∧ z+z=0 ∧ (doubleDom D).card = 100 ∧ counts D z 5 = 6 ∧
      ¬passes (doubleDom D).card (counts D z) := by
  intro E D z
  have he : E.card = 25 := by
    unfold E
    rw [product_card (finDom 5) (finDom 5),fin_card]
  have hd : (doubleDom D).card = 100 := by
    unfold D
    rw [group_order, product_card (finDom 2) E, fin_card, he]
  have hz : z ≠ 0 := fun h => (by decide : (1:Fin 2) ≠ 0) (congrArg Prod.fst h)
  have hz2 : z + z = 0 :=
    Prod.ext (by decide : (1:Fin 2)+1=0) (AddCommMonoid.zero_add _)
  let p := TwoFactors.short (0 : Fin 5 × Fin 5) (AddCommMonoid.zero_add _)
  have h5 : k E 5 = 6 := by
    have h := line_count E prime_five
    unfold E at h
    rw [tor_product,tor_cyclic (Nat.dvd_refl 5)] at h
    unfold E
    omega
  have hc := (histogram D E p hz hz2 (by rw [he];decide)).row₁ 5 (by rw [he];decide)
  have e : counts D z 5 = 6 := hc.trans h5
  exact ⟨hz,hz2,hd,e,by rw [hd]; exact counterexample e⟩

end
end Dicyclic.OrderTypes

end
section -- FlagCount

/-! Count the possible lifts H without identifying quotient representatives. -/
namespace Dicyclic.Flags
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {H U V S : A → Prop} {x z : A}

theorem translate_sz (d : Domain A) (H : A → Prop) (a : A) :
    sz d (fun y => H (y-a)) = sz d H := by
  change d.sum (fun x => ind H (x-a)) = d.sum (ind H)
  simp only [AddCommGroup.sub_eq_add_neg]
  exact d.translate (ind H) (-a)

theorem fiber_size (d : Domain A) (h : Base H) (hx : dbl H x) :
    sz d (fun y => H y ∧ y+y=x) = sz d (soc H) := by
  rw [show (fun y => H y ∧ y+y=x) = fun y => soc H (y-liftOf H x) from
    funext fun _ => propext (fiber h hx),translate_sz]

theorem subgroup_size (d : Domain A) (h : Base H) :
    sz d H = sz d (soc H) * sz d (dbl H) := by
  exact uniform_fibers d d (fun y => y+y) H (dbl H) _
    (fun y hy => ⟨y,hy,rfl⟩) (fun _ hx => fiber_size d h hx)

def adjoin (S : A → Prop) (z : A) (x : A) := S x ∨ S (x-z)

theorem adjoin_base (s : Base S) (h : S (z+z)) : Base (adjoin S z) where
  zero := .inl s.zero
  plus := by
    rintro x y (hx|hx) (hy|hy)
    · exact .inl (s.plus hx hy)
    · exact .inr (by rw [show x+y-z=x+(y-z) by grind]; exact s.plus hx hy)
    · exact .inr (by rw [show x+y-z=x-z+y by grind]; exact s.plus hx hy)
    · exact .inl (by rw [show x+y=x-z+(y-z)+(z+z) by grind]; exact s.plus (s.plus hx hy) h)
  neg := by
    rintro x (hx|hx)
    · exact .inl (s.neg hx)
    · exact .inr (by rw [show -x-z= -(x-z)-(z+z) by grind]; exact s.minus (s.neg hx) h)

theorem outside (s : Base S) (hz : ¬ S z) (x : A) (hx : S x) : ¬ S (x-z) := by
  intro e
  have aux := s.minus hx e
  rw [show x-(x-z)=z by grind] at aux
  exact hz aux

theorem adjoin_size (d : Domain A) (s : Base S) (hz : ¬ S z) :
    sz d (adjoin S z) = 2 * sz d S := by
  unfold adjoin
  rw [sz_union (outside s hz),translate_sz,Nat.two_mul]

def cut (S H : A → Prop) (x : A) := H x ∧ S (x+x)

theorem cut_flag (s : Base S) (h : realization (adjoin S z) V H) :
    realization S V (cut S H) := by
  refine ⟨⟨⟨h.1.zero,by rw [show (0:A)+0=0 by grind];exact s.zero⟩,?_,?_⟩,?_,?_⟩
  · rintro x y ⟨hx,sx⟩ ⟨hy,sy⟩
    exact ⟨h.1.plus hx hy,by rw [show x+y+(x+y)=x+x+(y+y) by grind]; exact s.plus sx sy⟩
  · rintro x ⟨hx,sx⟩
    exact ⟨h.1.neg hx,by rw [show -x + -x= -(x+x) by grind];exact s.neg sx⟩
  · funext y
    apply propext
    constructor
    · rintro ⟨x,⟨_,hs⟩,rfl⟩; exact hs
    · intro hy
      have aux : dbl H y := by rw [h.2.1]; exact .inl hy
      obtain ⟨x,hx,rfl⟩ := aux
      exact ⟨x,⟨hx,hy⟩,rfl⟩
  · rw [← h.2.2]
    funext x
    apply propext
    exact ⟨fun ⟨⟨a,_⟩,b⟩ => ⟨a,b⟩, fun ⟨a,b⟩ => ⟨⟨a,by rw [b]; exact s.zero⟩,b⟩⟩

theorem adjoin_flag (s : Base S) (hz : ¬ S z) (vz : V z) (e : x+x=z)
    (h : realization S V H) :
    realization (adjoin S z) V (adjoin H x) ∧ cut S (adjoin H x) = H := by
  have vx := vz
  rw [← h.2.2] at vx
  have hb := adjoin_base h.1 (show H (x+x) by rw [e]; exact vx.1)
  have hc : cut S (adjoin H x) = H := by
    funext a
    apply propext
    constructor
    · rintro ⟨ha,hs⟩
      rcases ha with h1|h2
      · exact h1
      · have h3 : S (a+a-z) := by
          rw [← h.2.1]
          exact ⟨_,h2,by grind⟩
        exact False.elim (outside s hz _ hs h3)
    · intro ha
      exact ⟨.inl ha,by rw [← h.2.1]; exact ⟨_,ha,rfl⟩⟩
  refine ⟨⟨hb,?_,?_⟩,hc⟩
  · funext a
    apply propext
    constructor
    · rintro ⟨y,(hy|hy),rfl⟩
      · exact .inl (by rw [← h.2.1];exact ⟨y,hy,rfl⟩)
      · exact .inr (by rw [← h.2.1];exact ⟨_,hy,by grind⟩)
    · rintro (ha|ha)
      · rw [← h.2.1] at ha
        obtain ⟨y,hy,rfl⟩ := ha
        exact ⟨_,.inl hy,rfl⟩
      · rw [← h.2.1] at ha
        obtain ⟨y,hy,ey⟩ := ha
        exact ⟨y+x,.inr (by rwa [show y+x-x=y by grind]),by grind⟩
  · rw [← h.2.2]
    funext a
    apply propext
    constructor
    · rintro ⟨ha,wa⟩
      have aux : cut S (adjoin H x) a := ⟨ha,by rw [wa];exact s.zero⟩
      rw [hc] at aux
      exact ⟨aux,wa⟩
    · exact fun ha => ⟨.inl ha.1,ha.2⟩

theorem recover (_s : Base S) (e : x+x=z) (h : realization (adjoin S z) V H)
    (hx : H x) : adjoin (cut S H) x = H := by
  funext y
  apply propext
  constructor
  · rintro (hy|hy)
    · exact hy.1
    · have aux := h.1.plus hy.1 hx
      rwa [show y-x+x=y by grind] at aux
  · intro hy
    have aux : adjoin S z (y+y) := by rw [← h.2.1];exact ⟨_,hy,rfl⟩
    rcases aux with a|b
    · exact .inl ⟨hy,a⟩
    · exact .inr ⟨h.1.minus hy hx,by rwa [show y-x+(y-x)=y+y-z by grind]⟩

def lifts (d : Domain A) (U V : A → Prop) := sz (predicates d) (realization U V)

/-- Count a subgroup and a chosen lift of z in two orders. -/
theorem lift_step (d : Domain A) (s : Base S) (hz : ¬ S z) (vz : V z)
    (ez : ∃ x, x+x=z) :
    lifts d (adjoin S z) V * sz d V = lifts d S V * sz d W := by
  let F (H : A → Prop) (x : A) := realization (adjoin S z) V H ∧ H x ∧ x+x=z
  let R (H : A → Prop) (x : A) := realization S V H ∧ x+x=z
  have eq : (predicates d).sum (fun H => sz d (F H)) =
      (predicates d).sum (fun H => sz d (R H)) := by
    unfold sz
    rw [Domain.swap,Domain.swap (predicates d)]
    apply d.congr
    intro x
    refine match_sel _ _ (p := fun H => F H x) (q := fun H => R H x)
      (fun H K => F H x ∧ cut S H = K) ?_ ?_ ?_
    · rintro H _ ⟨⟨h,hx,e⟩,rfl⟩
      exact ⟨⟨h,hx,e⟩,cut_flag s h,e⟩
    · intro H h
      exact ⟨_,fun _ => and_iff_right h⟩
    · rintro K ⟨h,e⟩
      obtain ⟨a,b⟩ := adjoin_flag s hz vz e h
      refine ⟨adjoin K x,?_⟩
      intro H
      constructor
      · rintro ⟨⟨hh,hx,_⟩,rfl⟩
        exact recover s e hh hx
      · rintro rfl
        exact ⟨⟨a,.inr (by rw [show x-x=0 by grind];exact h.1.zero),e⟩,b⟩
  unfold lifts sz
  rw [← Domain.mulRight,← Domain.mulRight]
  refine Eq.trans ?_ (eq.trans ?_)
  · apply Domain.congr
    intro H
    by_cases h : realization (adjoin S z) V H
    · have dz : dbl H z := by rw [h.2.1];exact .inr (by rw [show z-z=0 by grind];exact s.zero)
      simpa [F,ind,h,h.2.2,sz] using (fiber_size d h.1 dz).symm
    · simp [ind,F,h,sz]
      rw [show ind (fun _ : A => False) = fun _ => 0 by funext x;simp [ind]]
      simp [Domain.const]
  · apply Domain.congr
    intro H
    by_cases h : realization S V H
    · have full : Base (fun _ : A => True) := ⟨trivial,by intros; trivial,by intros; trivial⟩
      obtain ⟨y,ey⟩ := ez
      have hw : soc (fun _ : A => True) = W := funext fun _ => propext (and_iff_right trivial)
      simpa [R,h,ind,hw,sz] using fiber_size d full (show dbl (fun _ => True) z from ⟨y,trivial,ey⟩)
    · simp [ind,R,h,sz]
      rw [show ind (fun _ : A => False) = fun _ => 0 by funext x;simp [ind]]
      simp [Domain.const]

theorem lift_zero (d : Domain A) (v : Base V) (wv : ∀ x, V x → W x) :
    lifts d (fun x => x=0) V = 1 := by
  have he : soc V = V := funext fun x => propext
    ⟨fun h => h.1,fun h => ⟨h,wv x h⟩⟩
  apply sz_unique V
  · refine ⟨v,?_,he⟩
    funext x
    apply propext
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact wv y hy
    · rintro rfl
      exact ⟨0,v.zero,wv _ v.zero⟩
  · intro H h
    rw [← h.2.2]
    funext x
    apply propext
    refine ⟨fun hx => ⟨hx,?_⟩,fun hx => hx.1⟩
    have aux : dbl H (x+x) := ⟨x,hx,rfl⟩
    rwa [h.2.1] at aux

/-- A basis-free count. The simultaneous induction computes dim U. -/
theorem lift_power (d : Domain A) (u : Base U) (v : Base V)
    (uv : ∀ x, U x → V x) (wv : ∀ x, V x → W x)
    (onto : ∀ z : A, W z → ∃ x, x+x=z) :
    ∃ b : Nat, sz d U = 2^b ∧ lifts d U V * (sz d V)^b = (sz d W)^b := by
  have aux (xs : List A) :
      ∃ S : A → Prop, Base S ∧ (∀ x, S x → U x) ∧ (∀ x, x ∈ xs → U x → S x) ∧
        ∃ b : Nat, sz d S = 2^b ∧ lifts d S V * (sz d V)^b = (sz d W)^b := by
    induction xs with
    | nil =>
      refine ⟨fun x => x=0,⟨rfl,by grind,by grind⟩,by rintro _ rfl;exact u.zero,
        by simp,0,?_,?_⟩
      · exact sz_one _ _
      · simp [lift_zero d v wv]
    | cons z xs ih =>
      obtain ⟨S,s,su,all,b,szs,ct⟩ := ih
      by_cases h : U z ∧ ¬ S z
      · have vz := uv _ h.1
        have wz := wv _ vz
        refine ⟨adjoin S z,adjoin_base s (by rw [wz];exact s.zero),?_,?_,b+1,?_,?_⟩
        · rintro x (hx|hx)
          · exact su _ hx
          · have he := u.plus (su _ hx) h.1
            rwa [show x-z+z=x by grind] at he
        · intro x hx hu
          rcases List.mem_cons.mp hx with rfl|e
          · exact .inr (by rw [show x-x=0 by grind];exact s.zero)
          · exact .inl (all _ e hu)
        · rw [adjoin_size d s h.2,szs,Nat.pow_succ,Nat.mul_comm]
        · rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_comm ((sz d V)^b),
            ← Nat.mul_assoc,lift_step d s h.2 vz (onto _ wz),
            Nat.mul_right_comm,ct]
      · refine ⟨S,s,su,?_,b,szs,ct⟩
        intro x hx hu
        rcases List.mem_cons.mp hx with rfl|e
        · exact Classical.byContradiction fun a => h ⟨hu,a⟩
        · exact all _ e hu
  obtain ⟨S,_,su,all,e⟩ := aux d.items
  rwa [show S=U from funext fun x => propext ⟨su x,all x (d.complete x)⟩] at e

theorem lift_card (d : Domain A) (u : Base U) (v : Base V)
    (uv : ∀ x, U x → V x) (wv : ∀ x, V x → W x)
    (onto : ∀ z : A, W z → ∃ x, x+x=z) {b c r : Nat}
    (bU : sz d U = 2^b) (cV : sz d V = 2^c) (rW : sz d W = 2^r) :
    lifts d U V = 2^(b*(r-c)) := by
  obtain ⟨t,et,ct⟩ := lift_power d u v uv wv onto
  have cr : c ≤ r := by
    have e := sz_mono (d := d) wv
    rw [cV,rW] at e
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp e
  have e : t=b := Nat.le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_eq (et.symm.trans bU))) ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq (bU.symm.trans et)))
  rw [e,cV,rW,← Nat.pow_mul,← Nat.pow_mul] at ct
  apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (n := c*b) (by decide : 0 < 2))
  rw [ct,← Nat.pow_add,show b*(r-c)+c*b=r*b by
    rw [Nat.mul_comm b,← Nat.add_mul,Nat.sub_add_cancel cr]]

omit [IntModule A] in
theorem difference_sz (d : Domain A) (sub : ∀ x, S x → U x) :
    sz d (fun x => U x ∧ ¬ S x) = sz d U - sz d S := by
  have eq : U = fun x => (U x ∧ ¬ S x) ∨ S x := by
    funext x
    apply propext
    grind
  have h := congrArg (sz d) eq
  rw [sz_union (fun _ e => e.2)] at h
  omega

def gauss (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => gauss (n-1) k * (2^n-1) / (2^(k+1)-1)
termination_by k => k

def subs (d : Domain A) (S T : A → Prop) (size : Nat) (U : A → Prop) :=
  Base U ∧ (∀ x, S x → U x) ∧ (∀ x, U x → T x) ∧ sz d U = size

/-- Binary Gaussian coefficients with a prescribed common subspace. -/
theorem subspace_count (d : Domain A) {S T : A → Prop} (s : Base S)
    (t : Base T) (wt : ∀ x, T x → W x) (st : ∀ x, S x → T x)
    {n k : Nat} (kn : k ≤ n) (size : sz d T = 2^n * sz d S) :
    sz (predicates d) (subs d S T (2^k * sz d S)) = gauss n k := by
  induction k generalizing S n with
  | zero =>
    rw [gauss,Nat.pow_zero,Nat.one_mul]
    exact sz_unique S ⟨s,fun _ a => a,st,rfl⟩
      (fun _ h => (eq_of_incl h.2.1 h.2.2.2.symm).symm)
  | succ k ih =>
    obtain _|n := n
    · omega
    let p := subs d S T (2^(k+1) * sz d S)
    let R (U : A → Prop) (z : A) := p U ∧ U z ∧ ¬ S z
    have hleft : (predicates d).sum (fun U => sz d (R U)) =
        sz (predicates d) p * ((2^(k+1)-1)*sz d S) := by
      unfold sz
      rw [← Domain.mulRight]
      apply Domain.congr
      intro U
      by_cases h : p U
      · have e := difference_sz d h.2.1
        rw [h.2.2.2,← Nat.one_mul (sz d S)] at e
        simpa [R,h,ind,sz,Nat.sub_mul] using e
      · have he : ind (R U) = fun _ => 0 := by funext x;simp [ind,R,h]
        simp [he,ind,h,Domain.const]
    have hright : d.sum (fun z => sz (predicates d) (fun U => R U z)) =
        sz d (fun z => T z ∧ ¬ S z) * gauss n k := by
      unfold sz
      rw [← Domain.mulRight]
      apply Domain.congr
      intro z
      by_cases h : T z ∧ ¬ S z
      · have b := adjoin_base s (z := z) (by rw [wt z h.1];exact s.zero)
        have bt : ∀ x, adjoin S z x → T x := by
          rintro x (hx|hx)
          · exact st x hx
          · have e := t.plus (st _ hx) h.1
            rwa [show x-z+z=x by grind] at e
        have szb := adjoin_size d s h.2
        have hs : sz d T = 2^n * sz d (adjoin S z) := by
          rw [size,szb,Nat.pow_succ,Nat.mul_assoc]
        have e := ih b bt (n := n) (by omega) hs
        have eq : (fun U => R U z) = subs d (adjoin S z) T (2^k * sz d (adjoin S z)) := by
          rw [szb,← Nat.mul_assoc,← Nat.pow_succ]
          funext U
          apply propext
          constructor
          · rintro ⟨hu,hz,_⟩
            refine ⟨hu.1,?_,hu.2.2⟩
            rintro x (hx|hx)
            · exact hu.2.1 _ hx
            · have a := hu.1.plus (hu.2.1 _ hx) hz
              rwa [show x-z+z=x by grind] at a
          · rintro ⟨hu,a,r⟩
            exact ⟨⟨hu,fun x hx => a x (.inl hx),r⟩,
              a _ (.inr (by rw [show z-z=0 by grind];exact s.zero)),h.2⟩
        rw [eq]
        simpa [ind,h,sz] using e
      · have he : ind (fun U => R U z) = fun _ => 0 := by
          funext U
          apply ite_eq_right
          exact fun a => h ⟨a.1.2.2.1 z a.2.1,a.2.2⟩
        simp [he,h,ind,Domain.const]
    have eq : (predicates d).sum (fun U => sz d (R U)) =
        d.sum (fun z => sz (predicates d) (fun U => R U z)) :=
      Domain.swap _ _ (fun U z => ind (R U) z)
    rw [hleft,hright,difference_sz d st,size,← Nat.mul_assoc] at eq
    have hp : 0 < sz d S := sz_pos _ s.zero
    have hp' : 0 < 2^(k+1)-1 := by
      have := Nat.pow_pos (n := k) (by decide : 0 < 2)
      rw [Nat.pow_succ]
      omega
    have he : sz (predicates d) p * (2^(k+1)-1) = gauss n k * (2^(n+1)-1) := by
      apply Nat.eq_of_mul_eq_mul_right hp
      rw [eq,Nat.mul_assoc,Nat.sub_mul (2^(n+1)),Nat.one_mul,Nat.mul_comm]
    rw [gauss,Nat.add_sub_cancel,← he,Nat.mul_div_cancel _ hp']

def classAt (d : Domain A) (E : A → Prop) (b c : Nat) (H : A → Prop) :=
  Base H ∧ (∀ x, E x → H x) ∧ sz d (dbl H) = 2^b ∧ sz d (soc H) = 2^c

theorem sum_over_flags (d : Domain A) {E : A → Prop}
    (four : ∀ x : A, W (x+x)) (we : ∀ x, E x → W x) (b c : Nat) :
    sz (predicates d) (classAt d E b c) =
      (predicates d).sum (fun V => if subs d E W (2^c) V then
        (predicates d).sum (fun U => if subs d (fun x => x=0) V (2^b) U then
          lifts d U V else 0) else 0) := by
  unfold sz
  rw [Domain.split _ (predicates d) soc]
  apply Domain.congr
  intro V
  rw [Domain.split _ (predicates d) dbl]
  rw [show (if subs d E W (2^c) V then (predicates d).sum (fun U =>
    if subs d (fun x => x=0) V (2^b) U then lifts d U V else 0) else 0) =
    (predicates d).sum (fun U => if subs d E W (2^c) V ∧
      subs d (fun x => x=0) V (2^b) U then lifts d U V else 0) by
        by_cases hv : subs d E W (2^c) V <;> simp [hv,Domain.const]]
  apply Domain.congr
  intro U
  by_cases hv : subs d E W (2^c) V ∧ subs d (fun x => x=0) V (2^b) U
  · rw [ite_eq_left hv]
    apply Domain.congr
    intro H
    by_cases hu : dbl H = U ∧ soc H = V
    · have e : (∀ x, E x → H x) := fun x hx => (show soc H x by
        rw [hu.2]; exact hv.1.2.1 _ hx).1
      simp [ind,realization,hu.1,hu.2,classAt,hv.1.2.2.2,hv.2.2.2.2]
      simp only [and_iff_left e]
    · by_cases h : dbl H = U
      · have k : soc H ≠ V := fun a => hu ⟨h,a⟩
        simp [h,k,ind,realization]
      · simp [h,ind,realization]
  · rw [ite_eq_right hv]
    refine Eq.trans ?_ (show (predicates d).sum (fun _ => 0) = 0 by simp [Domain.const])
    apply Domain.congr
    intro H
    by_cases h : dbl H = U ∧ soc H = V
    · have hh : ¬ classAt d E b c H := by
        rintro ⟨a,e,bb,cc⟩
        apply hv
        rw [← h.1,← h.2]
        exact ⟨⟨soc_base a,fun x hx => ⟨e x hx,we x hx⟩,fun _ hx => hx.2,cc⟩,
          ⟨dbl_base a,by rintro _ rfl;exact (dbl_base a).zero,flag four a,bb⟩⟩
      simp [ind,hh]
    · simp only [ind]; grind

/-- The type count before choosing the external coset. -/
theorem flag_count (d : Domain A) {E : A → Prop} (e : Base E) (we : ∀ x, E x → W x)
    (four : ∀ x : A, W (x+x)) (onto : ∀ z : A, W z → ∃ x, x+x=z)
    {m r b c : Nat} (me : sz d E = 2^m) (rw' : sz d W = 2^r)
    (bc : b ≤ c) (mc : m ≤ c) (cr : c ≤ r) :
    sz (predicates d) (classAt d E b c) =
    gauss (r-m) (c-m) * gauss c b * 2^(b*(r-c)) := by
  have outer := subspace_count d e wbase (fun _ h => h) we
    (Nat.sub_le_sub_right cr m) (by rw [me,rw',← Nat.pow_add,Nat.sub_add_cancel (Nat.le_trans mc cr)])
  rw [me,← Nat.pow_add,Nat.sub_add_cancel mc] at outer
  rw [sum_over_flags d four we,← outer,Nat.mul_assoc]
  unfold sz
  rw [← Domain.mulRight]
  apply Domain.congr
  intro V
  by_cases hv : subs d E W (2^c) V
  · rw [ite_eq_left hv,ind,ite_eq_left hv,Nat.one_mul]
    have z : Base (fun x : A => x=0) := ⟨rfl,by grind,by grind⟩
    have inner := subspace_count d z hv.1 hv.2.2.1
      (by rintro _ rfl;exact hv.1.zero) bc (by rw [sz_one,Nat.mul_one,hv.2.2.2])
    rw [sz_one,Nat.mul_one] at inner
    rw [← inner]
    unfold sz
    rw [← Domain.mulRight]
    apply Domain.congr
    intro U
    by_cases hu : subs d (fun x => x=0) V (2^b) U
    · have a := lift_card d hu.1 hv.1 hu.2.2.1 hv.2.2.1 onto hu.2.2.2 hv.2.2.2 rw'
      simp [hu,ind,a]
    · simp [hu,ind]
  · simp [hv,ind]

theorem cardinal_square (d : Domain A) (four : ∀ x : A, W (x+x))
    (onto : ∀ z : A, W z → ∃ x, x+x=z) : d.card = sz d W * sz d W := by
  have h : Base (fun _ : A => True) := ⟨trivial,by intros; trivial,by intros;trivial⟩
  have e : dbl (fun _ : A => True) = W := by
    funext x
    apply propext
    constructor
    · rintro ⟨y,_,rfl⟩
      exact four y
    · intro hx
      obtain ⟨y,rfl⟩ := onto _ hx
      exact ⟨y,trivial,rfl⟩
  have f : soc (fun _ : A => True) = W := funext fun _ => propext (and_iff_right trivial)
  simpa only [sz_full,e,f] using subgroup_size d h

def weight (d : Domain A) (E : A → Prop) (b c : Nat) :=
  (predicates d).sum (fun H => if classAt d E b c H then d.card / sz d H else 0)

theorem flag_weight (d : Domain A) {E : A → Prop} (e : Base E) (we : ∀ x, E x → W x)
    (four : ∀ x : A, W (x+x)) (onto : ∀ z : A, W z → ∃ x, x+x=z)
    {m r b c : Nat} (me : sz d E = 2^m) (rw' : sz d W = 2^r)
    (bc : b ≤ c) (mc : m ≤ c) (cr : c ≤ r) :
    weight d E b c = gauss (r-m) (c-m) * gauss c b * 2^(b*(r-c)+2*r-b-c) := by
  rw [show b*(r-c)+2*r-b-c=b*(r-c)+(2*r-b-c) by omega,Nat.pow_add,← Nat.mul_assoc,
    ← flag_count d e we four onto me rw' bc mc cr]
  unfold weight sz
  rw [← Domain.mulRight]
  apply Domain.congr
  intro H
  by_cases h : classAt d E b c H
  · rw [ite_eq_left h,ind,ite_eq_left h,Nat.one_mul]
    change d.card / sz d H = _
    rw [subgroup_size d h.1,h.2.2.2,h.2.2.1,cardinal_square d four onto,rw',
      ← Nat.pow_add,← Nat.pow_add,show r+r=2*r-b-c+(c+b) by omega,Nat.pow_add]
    exact Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 2))
  · simp [h,ind]

def favorable (d : Domain A) (T : A → Prop) :=
  d.sum (fun y => sz d (fun x => T ((x-y)+(x-y))))

/-- Pulling back uniform coset choices to uniform representatives gives
the exact fraction |T ∩ W|/|W|. The event is constant on the two cosets. -/
theorem double_test (d : Domain A) (four : ∀ x : A, W (x+x))
    (onto : ∀ z : A, W z → ∃ x, x+x=z) (T : A → Prop) :
    favorable d T * sz d W = d.card^2 * sz d (soc T) := by
  have h : Base (fun _ : A => True) := ⟨trivial,by intros;trivial,by intros;trivial⟩
  have a : sz d (fun x => T (x+x)) = sz d W * sz d (soc T) := by
    apply uniform_fibers d d (fun x => x+x) _ _ _ (fun x hx => ⟨hx,four x⟩)
    rintro y ⟨hy,wy⟩
    obtain ⟨x,ex⟩ := onto _ wy
    have e : (fun a => T (a+a) ∧ a+a=y) = (fun a => True ∧ a+a=y) := by
      funext a
      apply propext
      grind
    have f : soc (fun _ : A => True) = W := funext fun _ => propext (and_iff_right trivial)
    rw [e,← f]
    exact fiber_size d h ⟨x,trivial,ex⟩
  have aux (y : A) : sz d (fun x => T ((x-y)+(x-y))) = sz d W * sz d (soc T) :=
    (translate_sz d (fun x => T (x+x)) y).trans a
  unfold favorable
  simp only [aux,d.const,Nat.pow_two]
  rw [cardinal_square d four onto]
  grind

end
end Dicyclic.Flags

end
section -- Intersection

/-! Intersection counts in binary spaces. Count a second subspace through a
fixed intersection by marking one vector outside that intersection. -/
namespace Dicyclic.Flags
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types
open scoped Classical
noncomputable section

theorem two_lt (n : Nat) : 0 < 2^(n+1)-1 := by
  have := Nat.pow_pos (n := n) (by decide : 0 < 2)
  rw [Nat.pow_succ]
  omega

theorem gaussian_rules (n : Nat) : ∀ k, k ≤ n →
    gauss (n+1) (k+1) * (2^(k+1)-1) = gauss n k * (2^(n+1)-1) ∧
    gauss n k * (2^(n+1)-1) = gauss (n+1) k * (2^(n+1-k)-1) := by
  induction n with
  | zero =>
    intro k h
    have : k=0 := by omega
    subst k
    simp [gauss]
  | succ n ih =>
    have first (k : Nat) (h : k ≤ n+1) :
        gauss (n+1+1) (k+1) * (2^(k+1)-1) = gauss (n+1) k * (2^(n+1+1)-1) := by
      rw [gauss,Nat.add_sub_cancel]
      apply Nat.div_mul_cancel
      by_cases e : k = n+1
      · rw [e]
        exact Nat.dvd_mul_left _ _
      obtain ⟨aux,prev⟩ := ih k (by omega)
      have id : 2^(n+1+1)-1 = 2^(n+1-k)-1 + 2^(n+1-k)*(2^(k+1)-1) := by
        rw [Nat.mul_sub,Nat.mul_one,← Nat.pow_add,show n+1-k+(k+1)=n+1+1 by omega]
        have := Nat.pow_pos (n := n+1-k) (by decide : 0 < 2)
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show n+1-k ≤ n+1+1 by omega)
        omega
      rw [id,Nat.mul_add,← prev,← aux,← Nat.mul_assoc]
      exact Nat.dvd_add (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
    intro k h
    refine ⟨first k h,?_⟩
    cases k with
    | zero => simp [gauss]
    | succ j =>
      obtain ⟨a,b⟩ := ih j (by omega)
      apply Nat.eq_of_mul_eq_mul_right (two_lt j)
      rw [Nat.mul_right_comm,a,b,Nat.mul_right_comm (gauss (n+1+1) (j+1)),first j (by omega)]
      rw [show n+1+1-(j+1)=n+1-j by omega,Nat.mul_right_comm]
variable {A : Type} [IntModule A] {S V U T : A → Prop}

def transverse (d : Domain A) (S V T : A → Prop) (r : Nat) (U : A → Prop) :=
  subs d S T r U ∧ meet U V = S

theorem shift_transverse (d : Domain A) {z : A} {r : Nat}
    (v : Base V) (sv : ∀ x, S x → V x) (hz : ¬ V z) :
    transverse d S V T r U ∧ U z ↔
    transverse d (adjoin S z) (adjoin V z) T r U := by
  constructor
  · rintro ⟨⟨⟨u,su,ut,a⟩,b⟩,uz⟩
    have ins : ∀ x, adjoin S z x → U x := by
      rintro x (h|h)
      · exact su _ h
      · have := u.plus (su _ h) uz
        rwa [show x-z+z=x by grind] at this
    refine ⟨⟨u,ins,ut,a⟩,?_⟩
    funext x
    apply propext
    constructor
    · rintro ⟨hx,hv|hv⟩
      · exact .inl (by rw [← b];exact ⟨hx,hv⟩)
      · exact .inr (by rw [← b];exact ⟨u.minus hx uz,hv⟩)
    · exact fun h => ⟨ins _ h,h.elim (fun a => .inl (sv _ a)) (fun a => .inr (sv _ a))⟩
  · rintro ⟨⟨u,su,ut,a⟩,eq⟩
    have h0 : U z := su z (by
      by_cases e : S 0
      · exact .inr (by rw [show z-z=0 by grind];exact e)
      · have e0 : adjoin S z 0 := by rw [← eq];exact ⟨u.zero,.inl v.zero⟩
        rcases e0 with h|h
        · exact False.elim (e h)
        · have aux := v.neg (sv _ h)
          rw [show -(0-z)=z by grind] at aux
          exact False.elim (hz aux))
    refine ⟨⟨⟨u,fun _ h => su _ (.inl h),ut,a⟩,?_⟩,h0⟩
    funext x
    apply propext
    constructor
    · rintro ⟨hu,hv⟩
      have h : adjoin S z x := by rw [← eq];exact ⟨hu,.inl hv⟩
      exact h.elim id (fun b => False.elim (outside v hz x hv (sv _ b)))
    · exact fun a => ⟨su _ (.inl a),sv _ a⟩

theorem transverse_count (d : Domain A) (s : Base S) (v : Base V) (t : Base T)
    (sv : ∀ x, S x → V x) (vt : ∀ x, V x → T x) (wt : ∀ x, T x → W x)
    {n e k : Nat} (kn : k ≤ n) (svs : sz d V = 2^e * sz d S)
    (stv : sz d T = 2^n * sz d V) :
    sz (predicates d) (transverse d S V T (2^k * sz d S)) = gauss n k * 2^(e*k) := by
  induction k generalizing n S V with
  | zero =>
    rw [gauss,Nat.pow_zero,Nat.one_mul,Nat.mul_zero,Nat.pow_zero,Nat.mul_one]
    refine sz_unique S ⟨⟨s,fun _ h => h,fun x h => vt _ (sv x h),rfl⟩,?_⟩
      (fun _ h => (eq_of_incl h.1.2.1 h.1.2.2.2.symm).symm)
    exact funext fun x => propext ⟨fun h => h.1,fun h => ⟨h,sv _ h⟩⟩
  | succ k ih =>
    obtain _|n := n
    · omega
    let P := transverse d S V T (2^(k+1) * sz d S)
    let F (U : A → Prop) (z : A) := P U ∧ U z ∧ ¬ S z
    have lef : (predicates d).sum (fun U => sz d (F U)) =
        sz (predicates d) P * ((2^(k+1)-1) * sz d S) := by
      unfold sz
      rw [← Domain.mulRight]
      apply Domain.congr
      intro U
      by_cases h : P U
      · have a := difference_sz d h.1.2.1
        rw [h.1.2.2.2] at a
        simpa [F,h,ind,sz,Nat.sub_mul] using a
      · have he : ind (F U) = fun _ => 0 := by funext x;simp [ind,F,h]
        simp [he,ind,h,Domain.const]
    have rig : d.sum (fun z => sz (predicates d) (fun U => F U z)) =
        sz d (fun z => T z ∧ ¬ V z) * (gauss n k * 2^(e*k)) := by
      unfold sz
      rw [← Domain.mulRight]
      apply Domain.congr
      intro z
      by_cases h : T z ∧ ¬ V z
      · have wz := wt z h.1
        have hs := adjoin_base s (z := z) (by rw [wz];exact s.zero)
        have hv := adjoin_base v (z := z) (by rw [wz];exact v.zero)
        have szs := adjoin_size d s (fun b => h.2 (sv _ b))
        have szv := adjoin_size d v h.2
        have st : ∀ x, adjoin S z x → adjoin V z x :=
          fun _ a => a.elim (fun b => .inl (sv _ b)) (fun b => .inr (sv _ b))
        have uv : ∀ x, adjoin V z x → T x := by
          rintro x (a|a)
          · exact vt _ a
          · have b := t.plus (vt _ a) h.1
            rwa [show x-z+z=x by grind] at b
        have he := ih hs hv st uv (n := n) (by omega) (by rw [szs,szv,svs,Nat.mul_left_comm])
          (by rw [stv,szv,Nat.pow_succ,Nat.mul_assoc])
        rw [szs,← Nat.mul_assoc,← Nat.pow_succ] at he
        have eq : (fun U => F U z) =
            transverse d (adjoin S z) (adjoin V z) T (2^(k+1) * sz d S) := by
          funext U
          apply propext
          rw [← shift_transverse d v sv h.2]
          exact ⟨fun a => ⟨a.1,a.2.1⟩,fun a => ⟨a.1,a.2,fun e => h.2 (sv _ e)⟩⟩
        rw [eq]
        simpa [ind,h,sz] using he
      · have he : ind (fun U => F U z) = fun _ => 0 := by
          funext U
          apply ite_eq_right
          rintro ⟨p,hz,nz⟩
          apply h
          exact ⟨p.1.2.2.1 _ hz,fun vz => nz (by rw [← p.2];exact ⟨hz,vz⟩)⟩
        simp [he,h,ind,Domain.const]
    have eq : (predicates d).sum (fun U => sz d (F U)) =
        d.sum (fun z => sz (predicates d) (fun U => F U z)) :=
      Domain.swap _ _ (fun U z => ind (F U) z)
    rw [lef,rig,difference_sz d vt,stv,svs,show 2^(n+1)*(2^e*sz d S)-2^e*sz d S =
      (2^(n+1)-1)*(2^e*sz d S) by rw [Nat.sub_mul,Nat.one_mul]] at eq
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (two_lt k) (sz_pos (d := d) _ s.zero))
    change sz (predicates d) P * _ = _
    rw [eq,Nat.mul_succ e k,Nat.pow_add 2 (e*k) e]
    have a := (gaussian_rules n k (by omega)).1
    rw [show gauss (n+1) (k+1) * (2^(e*k)*2^e) * ((2^(k+1)-1)*sz d S) =
        gauss (n+1) (k+1)*(2^(k+1)-1) * (2^(e*k)*2^e*sz d S) by ac_rfl,a]
    ac_rfl

/-- Given V of relative dimension a inside T, count the U of relative
dimension b meeting V in relative dimension h. All objects contain E. -/
theorem intersection_count (d : Domain A) {E : A → Prop} (e : Base E)
    (v : Base V) (t : Base T) (ev : ∀ x, E x → V x) (vt : ∀ x, V x → T x)
    (wt : ∀ x, T x → W x) {r a b h : Nat}
    (ha : h ≤ a) (hb : h ≤ b) (ar : a ≤ r) (br : b-h ≤ r-a)
    (sv : sz d V = 2^a * sz d E) (st : sz d T = 2^r * sz d E) :
    sz (predicates d) (fun U => subs d E T (2^b * sz d E) U ∧
       sz d (meet U V) = 2^h * sz d E) =
      gauss a h * gauss (r-a) (b-h) * 2^((a-h)*(b-h)) := by
  have choices := subspace_count d e v (fun x hx => wt x (vt x hx)) ev ha sv
  rw [← choices,Nat.mul_assoc]
  let P (U : A → Prop) := subs d E T (2^b * sz d E) U ∧
       sz d (meet U V) = 2^h * sz d E
  unfold sz
  rw [← Domain.mulRight]
  apply sum_fibers (f := fun U => meet U V)
  intro S
  change sz (predicates d) (fun U => P U ∧ meet U V = S) = ind (subs d E V (2^h * sz d E)) S * _
  by_cases hs : subs d E V (2^h * sz d E) S
  · rw [ind,ite_eq_left hs,Nat.one_mul]
    have a' : sz d V = 2^(a-h)*sz d S := by rw [sv,hs.2.2.2,← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel ha]
    have r' : sz d T = 2^(r-a)*sz d V := by rw [st,sv,← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel ar]
    have c := transverse_count d hs.1 v t hs.2.2.1 vt wt br a' r'
    rw [hs.2.2.2,← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel hb] at c
    refine Eq.trans ?_ c
    apply Domain.congr
    intro U
    have he : (P U ∧ meet U V = S) ↔ transverse d S V T (2^b * sz d E) U := by
      constructor
      · rintro ⟨⟨⟨u,_,ut,a⟩,_⟩,rfl⟩
        exact ⟨⟨u,fun _ h => h.1,ut,a⟩,rfl⟩
      · rintro ⟨⟨u,su,ut,a⟩,eq⟩
        exact ⟨⟨⟨u,fun x h => su x (hs.2.1 _ h),ut,a⟩,eq.symm ▸ hs.2.2.2⟩,eq⟩
    change ind (fun U => P U ∧ meet U V = S) U = _
    simp only [ind,he]
  · have hn : ind (fun U => P U ∧ meet U V = S) = fun _ => 0 := by
      funext U
      apply ite_eq_right
      rintro ⟨⟨⟨u,eu,_,_⟩,a⟩,rfl⟩
      exact hs ⟨meet_base u v,fun x h => ⟨eu _ h,ev x h⟩,fun _ h => h.2,a⟩
    change sz (predicates d) (fun U => P U ∧ meet U V = S) = _
    rw [ind,ite_eq_right hs,Nat.zero_mul]
    unfold sz
    rw [hn,Domain.const,Nat.mul_zero]
end
end Dicyclic.Flags

end
section -- Bounds

/-!
Positive series truncated at L = 7. All summands are computed by the
Lean kernel, with no input tables. The coordinates j and J are shifted
up by 7. The outer sum uses p = j + J and l = a + b where a, b are
flag gaps, so its signed displacement is p − 14 − s − e.

Write P(n) = odd(n) / 2^tri(n). Each flag weight has common denominator
W. Each kernel summand has denominator K. This is checked in weight_exact,
summand_exact and tail_exact. The four certificates compare integers after
clearing the common scale W²K. The analytic majorant on the omitted tails
and the identification with the group probabilities are separate steps.
-/

namespace Dicyclic.Bounds

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

def sigma : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sigma n f + f n

def odd : Nat → Nat
  | 0 => 1
  | n+1 => odd n * (2^(n+1)-1)

def tri (n : Nat) := n*(n+1)/2

/-- Number of binary r by c matrices spanning a fixed nonzero vector.
The r = 0 row is a dummy value multiplied by zero. Expose the first
column, separating zero, the specified vector, and all other choices.
The last case lifts every remaining column in two ways. -/
def hit : Nat → Nat → Nat
  | 0, _ => 0
  | _+1, 0 => 0
  | r+1, c+1 => hit (r+1) c + 2^((r+1)*c) + (2^(r+1)-2)*2^c*hit r c
termination_by structural _ c => c

def W := 2^112 * odd 14
def K := 2^1500 * odd 23 * odd 23
def scale := W * W * K

def exponent (s e j a : Nat) : Nat :=
  let x := j - a
  (x*x + j*j + 84 + 14*s + 7*e) - (13+s)*x - (13+s+e)*j

def weight (s e j a : Nat) : Nat :=
  2^(112 + tri a - exponent s e j a) * (odd 14 / odd a)

/-- Group flag pairs by p and l, reconstructing J = p − j, b = l − a. -/
def mass (s e p l : Nat) : Nat :=
  sigma (p+1) fun j =>
    if j ≤ 14 ∧ p-j ≤ 14 then
      sigma (l+1) fun a =>
        if a ≤ j ∧ l-a ≤ p-j then weight s e j a * weight s e (p-j) (l-a) else 0
    else 0

def summand (s e p l t : Nat) (top : Bool) : Nat :=
  let h := t + (p - (14+s+e))
  let k := t + (14+s+e-p)
  let r := k+l
  let c := h+e
  let q := 2^(r*c)
  let b := if top then q + (2^k-1)*hit r c else 2^k*q
  (odd 23 / odd h) * (odd 23 / odd k) * b * 2^(1500 + tri h + tri k - (h*k+k+r*c))

def subtotal (s e p : Nat) (top : Bool) : Nat :=
  sigma (p+1) fun l => mass s e p l * sigma 8 (fun t => summand s e p l t top)

def truncated (s e : Nat) (top : Bool) := sigma 29 (fun p => subtotal s e p top)

def tail := 512 * (432 * (scale / 2^56) + 81 * (scale / 2^64))

def bracket (s e target : Nat) : Prop :=
  target * (truncated s e false + tail) < truncated s e true * 10^12 ∧
  (truncated s e true + tail) * 10^12 < (target+1) * truncated s e false


/-- Every odd denominator product divides its larger counterpart. -/
theorem odd_div {a n : Nat} (h : a ≤ n) : odd n / odd a * odd a = odd n := by
  apply Nat.div_mul_cancel
  induction n with
  | zero =>
    have : a = 0 := by omega
    subst a
    exact Nat.dvd_refl _
  | succ n ih =>
    by_cases he : a = n+1
    · subst a
      exact Nat.dvd_refl _
    · rw [odd]
      exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)

private def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => allBelow n f && f n

private theorem checked {n i : Nat} {f : Nat → Bool} (h : allBelow n f = true)
    (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases eq : i = n
    · subst i
      exact h.2
    · exact ih h.1 (by omega)

def signed (s e j a : Nat) : Int :=
  let y := (j:Int)-7
  let x := y-a
  x*(x+1-s) + y*(y+1-e-s)

private theorem offsets :
    allBelow 2 (fun s => allBelow 2 (fun e => allBelow 15 (fun j => allBelow (j+1)
      (fun a => decide ((exponent s e j a : Int) = signed s e j a ∧
        exponent s e j a ≤ 112))))) = true := by decide +kernel

/-- Shifted natural coordinates encode exactly the signed exponent. -/
theorem exponent_correct {s e j a : Nat} (hs : s ≤ 1) (he : e ≤ 1)
    (hj : j ≤ 14) (ha : a ≤ j) :
    (exponent s e j a : Int) = signed s e j a ∧ exponent s e j a ≤ 112 := by
  have h := checked (i := s) offsets (by omega)
  have h' := checked (i := e) h (by omega)
  have h'' := checked (i := j) h' (by omega)
  exact of_decide_eq_true (checked (i := a) h'' (by omega))

theorem weight_exact {s e j a : Nat} (hs : s ≤ 1) (he : e ≤ 1)
    (hj : j ≤ 14) (ha : a ≤ j) :
    weight s e j a * 2^(exponent s e j a) * odd a = W * 2^(tri a) := by
  have h := (exponent_correct hs he hj ha).2
  have hd := odd_div (Nat.le_trans ha hj)
  have hp := Nat.pow_sub_mul_pow 2 (show exponent s e j a ≤ 112 + tri a by omega)
  unfold weight W
  rw [Nat.mul_right_comm _ (odd 14 / odd a), hp, Nat.mul_assoc, hd, Nat.pow_add]
  ac_rfl

theorem kernel_exact {h k r c b : Nat} (hh : h ≤ 21) (hk : k ≤ 23)
    (hr : r ≤ 51) (hc : c ≤ 22) (ht : h ≤ 7 ∨ k ≤ 7) :
    ((odd 23 / odd h) * (odd 23 / odd k) * b * 2^(1500 + tri h + tri k - (h*k+k+r*c))) *
      2^(h*k+k+r*c) * odd h * odd k = K * b * 2^(tri h) * 2^(tri k) := by
  have hrc := Nat.mul_le_mul hr hc
  have hhk : h*k ≤ 161 := by
    rcases ht with ht | ht
    · exact Nat.mul_le_mul ht hk
    · have := Nat.mul_le_mul hh ht
      omega
  have hp := Nat.pow_sub_mul_pow 2
    (show h*k+k+r*c ≤ 1500 + tri h + tri k by omega)
  have hd := odd_div (show h ≤ 23 by omega)
  have hd' := odd_div hk
  rw [Nat.mul_assoc _ (2^(1500 + tri h + tri k - (h*k+k+r*c))) _, hp, Nat.pow_add,
      Nat.pow_add]
  unfold K
  calc
    _ = (odd 23 / odd h * odd h) * (odd 23 / odd k * odd k) * b *
        2^1500 * 2^(tri h) * 2^(tri k) := by ac_rfl
    _ = _ := by rw [hd, hd']; ac_rfl

theorem bounds {s e p l t : Nat} (hs : s ≤ 1) (he : e ≤ 1)
    (hp : p ≤ 28) (hl : l ≤ p) (ht : t ≤ 7) :
    let h := t + (p - (14+s+e))
    let k := t + (14+s+e-p)
    h ≤ 21 ∧ k ≤ 23 ∧ k+l ≤ 51 ∧ h+e ≤ 22 ∧ (h ≤ 7 ∨ k ≤ 7) := by
  omega

theorem tail_exact :
    tail * 2^64 = 512 * (432 * 2^8 + 81) * scale ∧ 0 < scale := by decide +kernel

theorem summand_exact {s e p l t : Nat} (hs : s ≤ 1) (he : e ≤ 1)
    (hp : p ≤ 28) (hl : l ≤ p) (ht : t ≤ 7) (top : Bool) :
    let h := t + (p - (14+s+e))
    let k := t + (14+s+e-p)
    let r := k+l
    let c := h+e
    let q := 2^(r*c)
    let b := if top then q + (2^k-1)*hit r c else 2^k*q
    summand s e p l t top * 2^(h*k+k+r*c) * odd h * odd k =
      K * b * 2^(tri h) * 2^(tri k) := by
  obtain ⟨hh, hk, hr, hc, hm⟩ := bounds hs he hp hl ht
  exact kernel_exact hh hk hr hc hm

/-- Window for an arbitrary rational ratio a/b in units of 10⁻¹². -/
def window (target a b : Nat) :=
  target * b < a * 10^12 ∧ a * 10^12 < (target+1) * b

/-- Arbitrary rational tail increments bounded by the proposed majorant.
This is a conditional arithmetic implication only. -/
theorem enclosure {s e target : Nat} (valid : bracket s e target)
    (a b d : Nat) (hd : 0 < d) (ha : a ≤ tail*d) (hb : b ≤ tail*d) :
    window target (truncated s e true*d + a) (truncated s e false*d + b) := by
  obtain ⟨lo, hi⟩ := valid
  have l := Nat.mul_lt_mul_of_pos_right lo hd
  have u := Nat.mul_lt_mul_of_pos_right hi hd
  constructor
  · calc
      _ ≤ target * (truncated s e false*d + tail*d) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left hb _)
      _ = target * (truncated s e false + tail) * d := by rw [← Nat.add_mul, Nat.mul_assoc]
      _ < _ := l
      _ = truncated s e true*d * 10^12 := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · calc
      _ ≤ (truncated s e true*d + tail*d) * 10^12 :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_left ha _)
      _ = (truncated s e true + tail) * 10^12 * d := by rw [← Nat.add_mul]; ac_rfl
      _ < _ := u
      _ = (target+1) * (truncated s e false*d) := by rw [Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem separated {x y a b c d : Nat} (h : window x a b) (g : window y c d)
    (hxy : y < x) : c*b < a*d := by
  have hb : 0 < b := by
    have h' := h.2
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.mul_zero] at h'
    omega
  have hd : 0 < d := by
    have h' := g.2
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.mul_zero] at h'
    omega
  apply Nat.lt_of_mul_lt_mul_right (a := 10^12)
  calc
    _ = c*10^12*b := by ac_rfl
    _ < (y+1)*d*b := Nat.mul_lt_mul_of_pos_right g.2 hb
    _ ≤ x*d*b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hxy)
    _ = x*b*d := by ac_rfl
    _ < a*10^12*d := Nat.mul_lt_mul_of_pos_right h.1 hd
    _ = _ := by ac_rfl

theorem even_zero : bracket 0 0 641282638668 := by unfold bracket; decide +kernel
theorem odd_zero : bracket 1 0 640855225347 := by unfold bracket; decide +kernel
theorem even_nonzero : bracket 0 1 644055151948 := by unfold bracket; decide +kernel
theorem odd_nonzero : bracket 1 1 644055151948 := by unfold bracket; decide +kernel

/-- The two zero-square truncations stay strictly separated for all
rational perturbations in the allowed error ranges. -/
theorem parity_gap (a b c d m n : Nat) (hm : 0 < m) (hn : 0 < n)
    (ha : a ≤ tail*m) (hb : b ≤ tail*m) (hc : c ≤ tail*n) (hd : d ≤ tail*n) :
    (truncated 1 0 true*n + c) * (truncated 0 0 false*m + b) <
      (truncated 0 0 true*m + a) * (truncated 1 0 false*n + d) :=
  separated (enclosure even_zero a b m hm ha hb) (enclosure odd_zero c d n hn hc hd)
    (by decide)

end Dicyclic.Bounds

end
section -- MixedBase

/-! Positive series with m = 2d. The offset coordinates are shifted up by six.
The two flag sums p and v range from 0 to 24. For each pair of sums the
intersection variables h and k are determined by t = min(h,k).
All comparisons use integer arithmetic in the kernel. -/
namespace Dicyclic.Mixed
open Dicyclic.Bounds
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 24000

def power (d : Nat) := 380 + (2*d+19)*(2*d+32)
def amplitude (d : Nat) := 2^84 * odd (d+12)
def common (d : Nat) := 2^(power d) * odd 19 * odd 19
def scaleD (d : Nat) := amplitude d * amplitude d * common d

def energy (s i : Nat) := i*i + 30 + 6*s - (11+s)*i

def wt (s d i j : Nat) : Nat :=
  let a := d+j-i
  2^(84 + tri a - (energy s i + energy s j)) * (odd (d+12) / odd a)

def block (s d p v : Nat) : Nat :=
  sigma (p+1) fun i =>
    if i ≤ 12 ∧ p-i ≤ 12 then
      sigma (v+1) fun j =>
        if j ≤ 12 ∧ v-j ≤ 12 ∧ i ≤ d+j ∧ p-i ≤ d+(v-j) then
          wt s d i j * wt s d (p-i) (v-j) else 0
    else 0

def term (s d p v t : Nat) (top : Bool) : Nat :=
  let h := t + (v - (12+s))
  let k := t + (12+s-v)
  let c := h+2*d
  let r := c+12+s-p
  let a := (odd 19 / odd h) * (odd 19 / odd k)
  if top then
    a * (2^(r*c)+(2^k-1)*hit r c) * 2^(power d+tri h+tri k-(h*k+k+r*c))
  else a * 2^(power d+tri h+tri k-h*k)

def series (s d : Nat) (top : Bool) :=
  sigma 25 fun p => sigma 25 fun v =>
    block s d p v * sigma 7 (fun t => term s d p v t top)

def errorD (d : Nat) :=
  512 * (432 * (scaleD d / 2^42) + 81 * (scaleD d / 2^49))

def gap (d : Nat) : Prop :=
  let a := series 0 d true
  let b := series 0 d false + errorD d
  let c := series 1 d true + errorD d
  let f := series 1 d false
  10^6 * (c*b) + 17 * (b*f) < 10^6 * (a*f)

end Dicyclic.Mixed

end
section -- MixedScale

/-! Identify the unsigned terms of the even-multiplicity certificate.
No bound on d is needed for clearing denominators. -/
namespace Dicyclic.Mixed
open Dicyclic.Bounds

theorem energy_exact {s i : Nat} (hs : s ≤ 1) (hi : i ≤ 12) :
    (energy s i : Int) = ((i:Int)-6)*(i-6+1-s) ∧ energy s i ≤ 42 := by
  have h : ∀ s : Fin 2, ∀ i : Fin 13, (energy s.val i.val : Int) =
      ((i.val:Int)-6)*((i.val:Int)-6+1-s.val) ∧ energy s.val i.val ≤ 42 := by
    decide +kernel
  exact h ⟨s,by omega⟩ ⟨i,by omega⟩

theorem wt_exact {s i j : Nat} (hs : s ≤ 1) (hi : i ≤ 12) (hj : j ≤ 12) (d : Nat) :
    wt s d i j * 2^(energy s i + energy s j) * odd (d+j-i) =
    amplitude d * 2^(tri (d+j-i)) := by
  have h1 := (energy_exact hs hi).2
  have h2 := (energy_exact hs hj).2
  have hd := odd_div (show d+j-i ≤ d+12 by omega)
  have hp := Nat.pow_sub_mul_pow 2
    (show energy s i + energy s j ≤ 84 + tri (d+j-i) by omega)
  unfold wt amplitude
  rw [Nat.mul_right_comm _ (odd (d+12) / odd (d+j-i)), hp, Nat.mul_assoc, hd, Nat.pow_add]
  ac_rfl

/-- The numerator and denominator terms differ by the matrix factor. -/
theorem clear (d h k a b : Nat) (hh : h ≤ 19) (hk : k ≤ 19)
    (ha : a ≤ power d) :
    ((odd 19 / odd h)*(odd 19 / odd k)*b*2^(power d+tri h+tri k-a)) *
      2^a * odd h * odd k = common d * b * 2^(tri h) * 2^(tri k) := by
  unfold common
  generalize power d = L at *
  have hp := Nat.pow_sub_mul_pow 2 (show a ≤ L+tri h+tri k by omega)
  rw [Nat.mul_assoc _ (2^(L+tri h+tri k-a)) _, hp, Nat.pow_add, Nat.pow_add]
  calc
    _ = (odd 19 / odd h * odd h) * (odd 19 / odd k * odd k) * b *
        2^(L) * 2^(tri h) * 2^(tri k) := by ac_rfl
    _ = _ := by rw [odd_div hh, odd_div hk]; ac_rfl

theorem dimensions {s d i j u v t : Nat} (hs : s ≤ 1) (hj : j ≤ 12)
    (hv : v ≤ 12) (ht : t ≤ 6) (hi : i ≤ d+j) (hu : u ≤ d+v) :
    let h := t + (j+v-(12+s))
    let k := t + (12+s-(j+v))
    h ≤ 19 ∧ k ≤ 19 ∧ (h+2*d+12+s-(i+u)) = k+(d+j-i)+(d+v-u) := by
  omega

theorem evaluated {s p v t : Nat} (d : Nat) (hs : s ≤ 1) (hv : v ≤ 24) (ht : t ≤ 6) :
    let h := t + (v-(12+s))
    let k := t + (12+s-v)
    let c := h+2*d
    let r := c+12+s-p
    term s d p v t true * 2^(h*k+k+r*c) * odd h * odd k =
      common d * (2^(r*c)+(2^k-1)*hit r c) * 2^(tri h) * 2^(tri k) ∧
    term s d p v t false * 2^(h*k) * odd h * odd k =
      common d * 2^(tri h) * 2^(tri k) := by
  let h := t + (v-(12+s))
  let k := t + (12+s-v)
  let c := h+2*d
  let r := c+12+s-p
  have hh : h ≤ 19 := by unfold h; omega
  have hk : k ≤ 19 := by unfold k; omega
  have rc := Nat.mul_le_mul (show r ≤ 2*d+32 by unfold r c; omega)
      (show c ≤ 2*d+19 by unfold c; omega)
  rw [Nat.mul_comm (2*d+32) (2*d+19)] at rc
  have small := Nat.mul_le_mul hh hk
  have large : h*k+k+r*c ≤ power d := by unfold power; omega
  constructor
  · exact clear d h k _ _ hh hk large
  · have eq := clear d h k (h*k) 1 hh hk (by omega)
    simp only [Nat.mul_one] at eq
    exact eq

theorem tail_scaled (d : Nat) :
    errorD d * 2^49 = 512 * (432 * 2^7 + 81) * scaleD d := by
  have dv (n : Nat) (hn : n ≤ 84) : scaleD d / 2^n * 2^n = scaleD d := by
    apply Nat.div_mul_cancel
    unfold scaleD amplitude
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hn)
      (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_trans (Nat.dvd_mul_right _ _)
        (Nat.dvd_mul_right _ _)))
  have h := dv 42 (by decide)
  have g := dv 49 (by decide)
  unfold errorD
  rw [Nat.mul_assoc, Nat.add_mul, Nat.mul_assoc 81, g, Nat.mul_assoc 432,
      show (2:Nat)^49 = 2^42 * 2^7 by decide, ← Nat.mul_assoc (scaleD d / 2^42), h]
  rw [Nat.mul_assoc 512, Nat.add_mul, Nat.mul_assoc 432, Nat.mul_comm (2^7)]
end Dicyclic.Mixed

end
section -- Tails

/-!
Rational truncations for the positive series of §6. The partial sums use
symmetric lists for the four signed coordinates and a nonnegative list for
the last one. Bounds on *every* larger box give bounds on the sum represented
by its lower cut, without needing a library of real analysis.
-/
namespace Dicyclic.Tails

set_option maxHeartbeats 600000

def q (n : Nat) : Rat := (1/2 : Rat)^n

@[simp] theorem q_zero : q 0 = 1 := by simp [q]
theorem q_step (n : Nat) : q (n+1) = q n * (1/2) := Rat.pow_succ _ _
theorem q_pos (n : Nat) : 0 < q n := Rat.pow_pos (by decide +kernel)
theorem q_nn (n : Nat) : 0 ≤ q n := Rat.le_of_lt (q_pos n)

theorem q_mono {n m : Nat} (h : n ≤ m) : q m ≤ q n := by
  induction h with
  | refl => exact Rat.le_refl
  | @step m _ ih =>
    rw [q_step]
    have := q_nn m
    grind

theorem q_one (n : Nat) : q n ≤ 1 := by
  simpa only [q_zero] using q_mono (Nat.zero_le n)

def P : Nat → Rat
  | 0 => 1
  | n+1 => P n * (1 - q (n+1))

theorem P_unit (n : Nat) : 0 ≤ P n ∧ P n ≤ 1 := by
  induction n with
  | zero => rw [P]; decide +kernel
  | succ n ih =>
    rw [P]
    have hn : 0 ≤ 1 - q (n+1) := by have := q_one (n+1); grind
    have hu : 1 - q (n+1) ≤ 1 := by have := q_nn (n+1); grind
    exact ⟨Rat.mul_nonneg ih.1 hn, Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_left hu ih.1) (by rw [Rat.mul_one]; exact ih.2)⟩

theorem P_relative {a b : Nat} (h : a ≤ b) :
    P a * (1 - q a + q b) ≤ P b ∧ P b ≤ P a := by
  induction h with
  | refl => constructor <;> grind
  | @step b _ ih =>
    rw [P]
    have h1 := Rat.mul_le_mul_of_nonneg_right ih.2 (q_nn (b+1))
    have h2 := Rat.mul_nonneg (P_unit b).1 (q_nn (b+1))
    rw [q_step] at h1 h2 ⊢
    grind

theorem P_floor (b : Nat) : 1/4 ≤ P b := by
  cases b with
  | zero => rw [P]; decide +kernel
  | succ n =>
    have h := (P_relative (show 1 ≤ n+1 by omega)).1
    rw [show P 1 = 1/2 by decide +kernel, show q 1 = 1/2 by decide +kernel] at h
    have := q_nn (n+1)
    grind

theorem P_pos (a : Nat) : 0 < P a := by have := P_floor a; grind

def recip (a : Nat) := (P a)⁻¹

theorem recip_pos (a : Nat) : 0 < recip a := Rat.inv_pos.mpr (P_pos a)
theorem recip_nn (a : Nat) : 0 ≤ recip a := Rat.le_of_lt (recip_pos a)
theorem recip_bound (a : Nat) : recip a ≤ 4 := by
  apply Rat.le_of_mul_le_mul_right _ (P_pos a)
  rw [recip, Rat.inv_mul_cancel _ (Rat.ne_of_gt (P_pos a))]
  have := P_floor a
  grind

/-- Relative reweighting, including all increments of the even multiplicity. -/
theorem recip_pair {a b : Nat} (h : a ≤ b) :
    recip a ≤ recip b ∧ (1 - q a) * recip b ≤ recip a := by
  have ha := P_pos a
  have hb := P_pos b
  have ea : P a * recip a = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt ha)
  have eb : P b * recip b = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hb)
  obtain ⟨hl,hu⟩ := P_relative h
  have hlo : P a * (1-q a) ≤ P b := by
    have := Rat.mul_nonneg (P_unit a).1 (q_nn b)
    grind
  constructor
  · apply Rat.le_of_mul_le_mul_left _ ha
    rw [ea, ← eb]
    exact Rat.mul_le_mul_of_nonneg_right hu (recip_nn b)
  · apply Rat.le_of_mul_le_mul_left _ ha
    rw [ea, ← Rat.mul_assoc]
    apply Rat.le_trans (b := P b * recip b) _ (by rw [eb]; exact Rat.le_refl)
    exact Rat.mul_le_mul_of_nonneg_right hlo (recip_nn b)

def signed : Nat → List Int
  | 0 => [0]
  | n+1 => (n+1 : Int) :: -(n+1 : Int) :: signed n

def unsigned : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1) :: unsigned n

def sum {α : Type} : List α → (α → Rat) → Rat
  | [], _ => 0
  | a::xs, f => f a + sum xs f

def gauss (a i : Int) : Rat := q (i * (i + a)).toNat
def square (i : Nat) : Rat := q (i*i)
def Z (a : Int) (n : Nat) := sum (signed n) (gauss a)
def Y (n : Nat) := sum (unsigned n) square
def U (n : Nat) := 4 * q (n*(n+1))
def V (n : Nat) := 2 * q ((n+1)*(n+1))

private theorem gauss_each {a : Int} (ha : -1 ≤ a) (ha' : a ≤ 1) (n : Nat) :
    gauss a (n+1) ≤ q (n*(n+1)) ∧ gauss a (-(n+1)) ≤ q (n*(n+1)) := by
  have hv : (0 : Int) ≤ n+1 := by omega
  have h := Int.mul_le_mul_of_nonneg_left ha hv
  have h' := Int.mul_le_mul_of_nonneg_left ha' hv
  have hl : ((n*(n+1) : Nat) : Int) ≤ (n+1 : Int)*(n+1+a) := by
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
  have hr : ((n*(n+1) : Nat) : Int) ≤ -(n+1 : Int)*(-(n+1)+a) := by
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
  unfold gauss
  constructor <;> apply q_mono <;> omega

private theorem half {a b : Nat} (h : a+1 ≤ b) : q b ≤ q a * (1/2) := by
  rw [← q_step]
  exact q_mono h

theorem gauss_tail {a : Int} (ha : -1 ≤ a) (ha' : a ≤ 1) {L n : Nat} (h : L ≤ n) :
    Z a n + U n ≤ Z a L + U L := by
  induction h with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    have hq := half (show n*(n+1)+1 ≤ (n+1)*(n+1+1) by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega)
    have h1 := gauss_each ha ha' n
    have hz : Z a (n+1) = gauss a (n+1) + (gauss a (-(n+1)) + Z a n) := by
      simp only [Z, signed, sum]
    rw [hz]
    unfold U at *
    grind

theorem square_tail {L n : Nat} (h : L ≤ n) : Y n + V n ≤ Y L + V L := by
  induction h with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    have hq := half (show (n+1)*(n+1)+1 ≤ (n+1+1)*(n+1+1) by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega)
    have hy : Y (n+1) = q ((n+1)*(n+1)) + Y n := by simp only [Y, unsigned, sum, square]
    rw [hy]
    unfold V at *
    grind

theorem gauss_total {a : Int} (ha : -1 ≤ a) (ha' : a ≤ 1) (n : Nat) : Z a n ≤ 3 := by
  by_cases hn : 2 ≤ n
  · have h := gauss_tail ha ha' hn
    have hu : 0 ≤ U n := Rat.mul_nonneg (by decide +kernel) (q_nn _)
    have h0 : Z a 2 + U 2 ≤ 3 := by
      have : a = -1 ∨ a = 0 ∨ a = 1 := by omega
      rcases this with rfl | rfl | rfl <;> decide +kernel
    grind
  · have : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    have : n = 0 ∨ n = 1 := by omega
    rcases ‹a = -1 ∨ a = 0 ∨ a = 1› with rfl | rfl | rfl <;>
      rcases ‹n = 0 ∨ n = 1› with rfl | rfl <;> decide +kernel

theorem square_total (n : Nat) : Y n ≤ 2 := by
  have h := square_tail (Nat.zero_le n)
  have hv : 0 ≤ V n := Rat.mul_nonneg (by decide +kernel) (q_nn _)
  have h0 : Y 0 + V 0 ≤ 2 := by decide +kernel
  grind

/-- Expose the first column. Combine the two exceptional columns into
one term of weight 2 q(R+1) and the other columns into weight 1-q(R). -/
def probability : Nat → Nat → Rat
  | 0, _ => 0
  | _+1, 0 => 0
  | r+1, c+1 => q (r+1) * (probability (r+1) c + 1) + (1 - q r) * probability r c
termination_by structural _ c => c

def factor (k r c : Nat) := q k + (1 - q k) * probability r c

theorem probability_unit (r c : Nat) : 0 ≤ probability r c ∧ probability r c ≤ 1 := by
  induction c generalizing r with
  | zero => cases r <;> rw [probability] <;> decide +kernel
  | succ c ih =>
    cases r with
    | zero => rw [probability]; decide +kernel
    | succ r =>
      have h := ih r
      have h' := ih (r+1)
      have hn : 0 ≤ 1 - q r := by have := q_one r; grind
      have h1 := Rat.mul_nonneg hn h.1
      have h2 := Rat.mul_le_mul_of_nonneg_left h.2 hn
      have h3 := Rat.mul_nonneg (q_nn r) h'.1
      have h4 := Rat.mul_le_mul_of_nonneg_left h'.2 (q_nn r)
      have h5 := q_nn r
      rw [probability, q_step]
      grind

theorem factor_unit (k r c : Nat) : 0 ≤ factor k r c ∧ factor k r c ≤ 1 := by
  have h := probability_unit r c
  have hn : 0 ≤ 1 - q k := by have := q_one k; grind
  have h1 := Rat.mul_nonneg hn h.1
  have h2 := Rat.mul_le_mul_of_nonneg_left h.2 hn
  have h3 := q_nn k
  unfold factor
  grind

/-- A single common increment of both matrix dimensions. -/
theorem first_column (r c : Nat) :
    probability (r+1) (c+1) ≤ probability r c + q r ∧
    probability r c ≤ probability (r+1) (c+1) + q r := by
  have h := probability_unit r c
  have h' := probability_unit (r+1) c
  have h1 := Rat.mul_nonneg (q_nn r) h.1
  have h2 := Rat.mul_le_mul_of_nonneg_left h.2 (q_nn r)
  have h3 := Rat.mul_nonneg (q_nn r) h'.1
  have h4 := Rat.mul_le_mul_of_nonneg_left h'.2 (q_nn r)
  have h5 := q_nn r
  rw [probability, q_step]
  grind

theorem diagonal (r c t : Nat) :
    probability (r+t) (c+t) + 2*q (r+t) ≤ probability r c + 2*q r ∧
    probability r c + 2*q (r+t) ≤ probability (r+t) (c+t) + 2*q r := by
  induction t with
  | zero => simp only [Nat.add_zero]; exact ⟨Rat.le_refl, Rat.le_refl⟩
  | succ t ih =>
    have := first_column (r+t) (c+t)
    rw [← Nat.add_assoc, ← Nat.add_assoc, q_step]
    grind

def eps := q 50
def slack := 1 - q 20

theorem factor_shift (k r c t : Nat) (hr : 52 ≤ r) :
    factor k (r+t) (c+t) ≤ factor k r c + eps ∧
    factor k r c ≤ factor k (r+t) (c+t) + eps := by
  have h := diagonal r c t
  have hq := q_nn (r+t)
  have hn : 0 ≤ 1 - q k := by have := q_one k; grind
  have hl := Rat.mul_le_mul_of_nonneg_left h.1 hn
  have hu := Rat.mul_le_mul_of_nonneg_left h.2 hn
  have hg := Rat.mul_nonneg hn hq
  have hk := Rat.mul_nonneg (q_nn k) (q_nn r)
  have h1 := q_mono hr
  have h2 : 2*q 52 ≤ eps := by decide +kernel
  unfold factor
  grind

theorem slack_pair {a b : Nat} (ha : 20 ≤ a) (h : a ≤ b) :
    recip a ≤ recip b ∧ slack * recip b ≤ recip a := by
  have h1 := recip_pair h
  have h2 := Rat.mul_le_mul_of_nonneg_right (q_mono ha) (recip_nn b)
  unfold slack
  grind


variable {α : Type}

theorem sum_nonneg (xs : List α) {f : α → Rat} (h : ∀ i ∈ xs, 0 ≤ f i) :
    0 ≤ sum xs f := by
  induction xs with
  | nil => rw [sum]; exact Rat.le_refl
  | cons a xs ih =>
    rw [sum]
    exact Rat.add_nonneg (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem sum_mono (xs : List α) {f g : α → Rat} (h : ∀ i ∈ xs, f i ≤ g i) :
    sum xs f ≤ sum xs g := by
  induction xs with
  | nil => simp only [sum]; exact Rat.le_refl
  | cons a xs ih =>
    have h1 := h a (by simp)
    have h2 := ih fun i hi => h i (by simp [hi])
    simp only [sum]
    grind

theorem sum_left (xs : List α) (a : Rat) (f : α → Rat) :
    sum xs (fun x => a * f x) = a * sum xs f := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => rw [sum, sum, ih, Rat.mul_add]

theorem sum_right (xs : List α) (a : Rat) (f : α → Rat) :
    sum xs (fun x => f x * a) = sum xs f * a := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => rw [sum, sum, ih, Rat.add_mul]

theorem sum_sub (xs : List α) (f g : α → Rat) :
    sum xs (fun x => f x - g x) = sum xs f - sum xs g := by
  induction xs with
  | nil => simp only [sum]; decide +kernel
  | cons x xs ih => rw [sum, sum, sum, ih]; grind

theorem signed_mono {L n : Nat} (h : L ≤ n) {f : Int → Rat} (hp : ∀ i, 0 ≤ f i) :
    sum (signed L) f ≤ sum (signed n) f := by
  induction h with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    have hp1 := hp (n+1)
    have hp2 := hp (-(n+1))
    simp only [signed, sum]
    grind

theorem unsigned_mono {L n : Nat} (h : L ≤ n) {f : Nat → Rat} (hp : ∀ i, 0 ≤ f i) :
    sum (unsigned L) f ≤ sum (unsigned n) f := by
  induction h with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    have hp1 := hp (n+1)
    simp only [unsigned, sum]
    grind

abbrev Kernel := Int → Int → Int → Int → Nat → Rat

def box (n : Nat) (f : Kernel) :=
  sum (signed n) fun i => sum (signed n) fun j =>
  sum (signed n) fun u => sum (signed n) fun v =>
  sum (unsigned n) fun b => f i j u v b

theorem box_sub (n : Nat) (f g : Kernel) :
    box n (fun i j u v b => f i j u v b - g i j u v b) = box n f - box n g := by
  simp only [box, sum_sub]

theorem box_left (n : Nat) (a : Rat) (f : Kernel) :
    box n (fun i j u v b => a * f i j u v b) = a * box n f := by
  simp only [box, sum_left]

theorem box_cmp (n : Nat) {f g : Kernel}
    (h : ∀ i ∈ signed n, ∀ j ∈ signed n, ∀ u ∈ signed n, ∀ v ∈ signed n,
      ∀ b ∈ unsigned n, f i j u v b ≤ g i j u v b) : box n f ≤ box n g := by
  unfold box
  exact sum_mono _ fun i hi => sum_mono _ fun j hj => sum_mono _ fun u hu =>
    sum_mono _ fun v hv => sum_mono _ fun b hb => h i hi j hj u hu v hv b hb

theorem box_mono {f : Kernel} {L n : Nat} (h : L ≤ n)
    (hp : ∀ i j u v b, 0 ≤ f i j u v b) : box L f ≤ box n f := by
  unfold box
  apply Rat.le_trans (signed_mono h fun i => sum_nonneg _ fun j _ =>
    sum_nonneg _ fun u _ => sum_nonneg _ fun v _ => sum_nonneg _ fun b _ => hp i j u v b)
  apply sum_mono; intro i _
  apply Rat.le_trans (signed_mono h fun j => sum_nonneg _ fun u _ =>
    sum_nonneg _ fun v _ => sum_nonneg _ fun b _ => hp i j u v b)
  apply sum_mono; intro j _
  apply Rat.le_trans (signed_mono h fun u => sum_nonneg _ fun v _ =>
    sum_nonneg _ fun b _ => hp i j u v b)
  apply sum_mono; intro u _
  apply Rat.le_trans (signed_mono h fun v => sum_nonneg _ fun b _ => hp i j u v b)
  apply sum_mono; intro v _
  exact unsigned_mono h (hp i j u v)

/-- Exact product majorant: two flag-gap and two intersection denominators. -/
def major (a c : Int) : Kernel := fun i j u v b =>
  256 * (gauss a i * (gauss c j * (gauss a u * (gauss c v * square b))))

theorem major_exact (a c : Int) (n : Nat) :
    box n (major a c) = 256 * (Z a n * (Z c n * (Z a n * (Z c n * Y n)))) := by
  simp only [box, major, Z, Y, sum_left, sum_right]


theorem prod_le {a b c d : Rat} (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) :
    a*c ≤ b*d := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hab hc)
      (Rat.mul_le_mul_of_nonneg_left hcd (Rat.le_trans ha hab))

private structure Range (l n M E : Rat) : Prop where
  nn : 0 ≤ l
  pos : 0 ≤ n
  hi : n ≤ M
  lo : l ≤ M
  err : n - l ≤ E
  em : 0 ≤ E

private theorem Range.mul {l n M E l' n' M' E' : Rat}
    (h : Range l n M E) (g : Range l' n' M' E') :
    Range (l*l') (n*n') (M*M') (E*M' + M*E') := by
  have hm := Rat.le_trans h.pos h.hi
  have gm := Rat.le_trans g.pos g.hi
  refine ⟨Rat.mul_nonneg h.nn g.nn, Rat.mul_nonneg h.pos g.pos,
    prod_le h.pos g.pos h.hi g.hi, prod_le h.nn g.nn h.lo g.lo, ?_,
    Rat.add_nonneg (Rat.mul_nonneg h.em gm) (Rat.mul_nonneg hm g.em)⟩
  have hl := Rat.mul_le_mul_of_nonneg_right h.err g.pos
  have hr := Rat.mul_le_mul_of_nonneg_left g.err h.nn
  have h1 := Rat.mul_le_mul_of_nonneg_left g.hi h.em
  have h2 := Rat.mul_le_mul_of_nonneg_right h.lo g.em
  grind

private theorem zRange {a : Int} (ha : -1 ≤ a) (ha' : a ≤ 1) {L n : Nat} (h : L ≤ n) :
    Range (Z a L) (Z a n) 3 (U L) := by
  have hu (b : Nat) : 0 ≤ U b := Rat.mul_nonneg (by decide +kernel) (q_nn _)
  have hz (b : Nat) : 0 ≤ Z a b := sum_nonneg _ (fun i _ => q_nn _)
  refine ⟨hz _, hz _, gauss_total ha ha' n, gauss_total ha ha' L, ?_, hu _⟩
  have ht := gauss_tail ha ha' h
  have := hu n
  grind

private theorem yRange {L n : Nat} (h : L ≤ n) : Range (Y L) (Y n) 2 (V L) := by
  have hv (b : Nat) : 0 ≤ V b := Rat.mul_nonneg (by decide +kernel) (q_nn _)
  have hy (b : Nat) : 0 ≤ Y b := sum_nonneg _ (fun i _ => q_nn _)
  refine ⟨hy _, hy _, square_total n, square_total L, ?_, hv _⟩
  have ht := square_tail h
  have := hv n
  grind

def tail (L : Nat) := 512 * (432*q (L*(L+1)) + 81*q ((L+1)*(L+1)))

theorem major_tail {a c : Int} (ha : -1 ≤ a) (ha' : a ≤ 1)
    (hc : -1 ≤ c) (hc' : c ≤ 1) {L n : Nat} (h : L ≤ n) :
    box n (major a c) - box L (major a c) ≤ tail L := by
  have x := zRange ha ha' h
  have y := zRange hc hc' h
  have e := (x.mul (y.mul (x.mul (y.mul (yRange h))))).err
  rw [major_exact, major_exact]
  unfold U V at e
  unfold tail
  grind

theorem dominated_tail {a c : Int} (ha : -1 ≤ a) (ha' : a ≤ 1)
    (hc : -1 ≤ c) (hc' : c ≤ 1) {L n : Nat} (h : L ≤ n) {f : Kernel}
    (hf : ∀ i j u v b, f i j u v b ≤ major a c i j u v b) :
    box n f ≤ box L f + tail L := by
  have hh := box_mono (f := fun i j u v b => major a c i j u v b - f i j u v b)
    h (fun i j u v b => (Rat.le_iff_sub_nonneg _ _).mp (hf i j u v b))
  rw [box_sub, box_sub] at hh
  have he := major_tail ha ha' hc hc' h
  grind


/-- Parameters d=0 give §6.1 and e=0 gives §6.2. The short
multiplicity is 2*d+e and the parity is s. -/
structure Params where
  s : Nat
  e : Nat
  d : Nat
  hs : s ≤ 1
  he : e ≤ 1

namespace Params

variable (p : Params)

def A : Int := 1 - (p.s : Int)
def C : Int := 1 - (p.s : Int) - (p.e : Int)
def gap (i j : Int) := ((p.d : Int) + j - i).toNat
def ok (i j : Int) := i ≤ (p.d : Int) + j
instance (i j : Int) : Decidable (p.ok i j) := by unfold ok; infer_instance

def h (j v : Int) (b : Nat) := b + (j + v - p.s - p.e).toNat
def k (j v : Int) (b : Nat) := b + ((p.s : Int) + p.e - j - v).toNat
def rows (i j u v : Int) (b : Nat) := p.k j v b + p.gap i j + p.gap u v
def cols (j v : Int) (b : Nat) := p.h j v b + 2*p.d + p.e
def F (i j u v : Int) (b : Nat) :=
  factor (p.k j v b) (p.rows i j u v b) (p.cols j v b)

def bare (i j u v : Int) (b : Nat) :=
  gauss p.A i * (gauss p.C j * (gauss p.A u * (gauss p.C v *
    (q (p.h j v b * p.k j v b) * (recip (p.h j v b) * recip (p.k j v b))))))

def mass (i j u v : Int) (b : Nat) :=
  if p.ok i j ∧ p.ok u v then
    p.bare i j u v b * (recip (p.gap i j) * recip (p.gap u v))
  else 0

def kernel (top : Bool) : Kernel := fun i j u v b =>
  if top then p.mass i j u v b * p.F i j u v b else p.mass i j u v b

def partialSum (top : Bool) (n : Nat) := box n (p.kernel top)

theorem bare_nn (i j u v : Int) (b : Nat) : 0 ≤ p.bare i j u v b := by
  unfold bare gauss
  repeat' first | apply Rat.mul_nonneg | apply q_nn | apply recip_nn

theorem mass_nn (i j u v : Int) (b : Nat) : 0 ≤ p.mass i j u v b := by
  unfold mass
  split
  · exact Rat.mul_nonneg (p.bare_nn i j u v b) (Rat.mul_nonneg (recip_nn _) (recip_nn _))
  · exact Rat.le_refl

theorem kernel_unit (top : Bool) (i j u v : Int) (b : Nat) :
    0 ≤ p.kernel top i j u v b ∧ p.kernel top i j u v b ≤ p.mass i j u v b := by
  have hn := p.mass_nn i j u v b
  have hf : 0 ≤ p.F i j u v b ∧ p.F i j u v b ≤ 1 := factor_unit _ _ _
  cases top with
  | false => exact ⟨hn, Rat.le_refl⟩
  | true =>
    have hh := Rat.mul_le_mul_of_nonneg_left hf.2 hn
    rw [Rat.mul_one] at hh
    exact ⟨Rat.mul_nonneg hn hf.1, hh⟩

theorem mass_dom (i j u v : Int) (b : Nat) :
    p.mass i j u v b ≤ major p.A p.C i j u v b := by
  have hg (a x : Int) : 0 ≤ gauss a x := q_nn _
  have g : 0 ≤ gauss p.A i * (gauss p.C j * (gauss p.A u * gauss p.C v)) :=
    Rat.mul_nonneg (hg _ _) (Rat.mul_nonneg (hg _ _) (Rat.mul_nonneg (hg _ _) (hg _ _)))
  have hb : 0 ≤ square b := q_nn _
  have hk : q (p.h j v b * p.k j v b) ≤ square b :=
    q_mono (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hr (m n : Nat) : recip m * recip n ≤ 16 := by
    have hh := prod_le (recip_nn _) (recip_nn _) (recip_bound m) (recip_bound n)
    exact Rat.le_trans hh (by decide +kernel)
  have hm := Rat.mul_le_mul_of_nonneg_left hk g
  unfold mass
  split
  · have h1 := Rat.mul_le_mul_of_nonneg_left (hr (p.gap i j) (p.gap u v)) (p.bare_nn i j u v b)
    have h2 := Rat.mul_le_mul_of_nonneg_left (hr (p.h j v b) (p.k j v b))
      (Rat.mul_nonneg g (q_nn (p.h j v b * p.k j v b)))
    unfold bare at h1 ⊢
    unfold major
    grind
  · unfold major
    have := Rat.mul_nonneg g hb
    grind

theorem partial_mono {L n : Nat} (h : L ≤ n) (top : Bool) :
    p.partialSum top L ≤ p.partialSum top n :=
  box_mono h fun i j u v b => (p.kernel_unit top i j u v b).1

theorem partial_tail {L n : Nat} (h : L ≤ n) (top : Bool) :
    p.partialSum top n ≤ p.partialSum top L + tail L := by
  have hs := p.hs
  have he := p.he
  apply dominated_tail (a := p.A) (c := p.C) (by unfold A; omega) (by unfold A; omega)
    (by unfold C; omega) (by unfold C; omega) h
  exact fun i j u v b => Rat.le_trans (p.kernel_unit top i j u v b).2 (p.mass_dom i j u v b)

end Params


theorem tail_pos (L : Nat) : 0 < tail L := by
  have h := q_pos (L*(L+1))
  have k := q_pos ((L+1)*(L+1))
  unfold tail
  grind

theorem tail_decay (n : Nat) : tail n * ((n : Rat)+1) ≤ 262656 := by
  have h1 : q n * ((n : Rat)+1) ≤ 1 := by
    induction n with
    | zero => rw [q_zero]; decide +kernel
    | succ n ih =>
      have := q_one n
      rw [q_step, Rat.natCast_add, Rat.natCast_ofNat]
      grind
  have h2 : n ≤ n*(n+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have h3 : n ≤ (n+1)*(n+1) := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hd : 0 ≤ (n : Rat)+1 := Rat.add_nonneg Rat.natCast_nonneg (by decide +kernel)
  have hl := Rat.mul_le_mul_of_nonneg_right (q_mono h2) hd
  have hr := Rat.mul_le_mul_of_nonneg_right (q_mono h3) hd
  unfold tail
  grind

theorem tail_small (x : Rat) (hx : 0 < x) :
    ∃ L : Nat, ∀ n, L ≤ n → tail n < x := by
  let L := (262656 / x).floor.toNat
  refine ⟨L, fun n hn => ?_⟩
  have hn' : ((262656 / x).floor : Rat) ≤ n := by
    rw [← Rat.intCast_natCast, Rat.intCast_le_intCast]
    unfold L at hn
    omega
  have hf := Rat.lt_floor_add_one (262656 / x)
  have h : 262656 / x < (n : Rat) + 1 := by grind
  have hu := (Rat.div_lt_iff hx).mp h
  have hd := tail_decay n
  have hpos : 0 ≤ (n : Rat)+1 := Rat.add_nonneg Rat.natCast_nonneg (by decide +kernel)
  apply Rat.lt_of_mul_lt_mul_right _ hpos
  grind

namespace Params

variable (p : Params)

theorem denom_pos (n : Nat) : 0 < p.partialSum false n := by
  have h : 0 < p.partialSum false 0 := by
    have h0 : p.ok 0 0 := by unfold ok; omega
    simp only [partialSum, box, signed, unsigned, sum, kernel, Bool.false_eq_true,
      ↓reduceIte, mass, h0, and_self, Rat.add_zero]
    unfold bare gauss
    repeat' first | apply Rat.mul_pos | apply q_pos | apply recip_pos
  have := p.partial_mono (Nat.zero_le n) false
  grind

theorem unit (n : Nat) : 0 ≤ p.partialSum true n ∧ p.partialSum true n ≤ p.partialSum false n := by
  constructor
  · unfold partialSum box
    exact sum_nonneg _ fun i _ => sum_nonneg _ fun j _ => sum_nonneg _ fun u _ =>
      sum_nonneg _ fun v _ => sum_nonneg _ fun b _ => (p.kernel_unit true i j u v b).1
  · exact box_cmp n fun i _ j _ u _ v _ b _ => (p.kernel_unit true i j u v b).2

theorem all_boxes (top : Bool) (L n : Nat) :
    p.partialSum top n ≤ p.partialSum top L + tail L := by
  cases Nat.le_total L n with
  | inl h => exact p.partial_tail h top
  | inr h =>
    have := p.partial_mono h top
    have := tail_pos L
    grind

/-- Lower Dedekind cut of the ratio of the two suprema: the numerator
has a partial sum above x times a positive upper bound for the denominator.
This definition does not refer to the truncation error estimate. -/
def meanCut (x : Rat) : Prop :=
  ∃ n : Nat, ∃ b : Rat, 0 < b ∧ (∀ j, p.partialSum false j ≤ b) ∧
    x * b < p.partialSum true n

def lower (L : Nat) := p.partialSum true L / (p.partialSum false L + tail L)
def upper (L : Nat) := (p.partialSum true L + tail L) / p.partialSum false L

theorem lower_mem {x : Rat} {L : Nat} (hx : x < p.lower L) : p.meanCut x := by
  have hd := p.denom_pos L
  have ht := tail_pos L
  have hb : 0 < p.partialSum false L + tail L := by grind
  exact ⟨L, _, hb, p.all_boxes false L, (Rat.lt_div_iff hb).mp hx⟩

theorem upper_bound {x : Rat} (hx : p.meanCut x) (L : Nat) : x < p.upper L := by
  obtain ⟨n,b,hb,hu,hx⟩ := hx
  have hd := p.denom_pos L
  have ha := p.all_boxes true L n
  have ht := tail_pos L
  apply (Rat.lt_div_iff hd).mpr
  cases (Rat.le_total : 0 ≤ x ∨ x ≤ 0) with
  | inl h =>
    have := Rat.mul_le_mul_of_nonneg_left (hu L) h
    grind
  | inr h =>
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hd)
    have := (p.unit L).1
    grind

/-- Exhaustion by finite enclosures is exact as a statement about cuts. -/
theorem mean_iff (x : Rat) :
    p.meanCut x ↔ ∃ L, x < p.lower L := by
  refine ⟨?_, fun ⟨_,hx⟩ => p.lower_mem hx⟩
  rintro ⟨n,b,hb,hu,hx⟩
  have ht : 0 < p.partialSum true n - x*b := by grind
  cases (Rat.le_total : x ≤ 0 ∨ 0 ≤ x) with
  | inl h =>
    refine ⟨n, (Rat.lt_div_iff (by have := p.denom_pos n; have := tail_pos n; grind)).mpr ?_⟩
    have h0 := (p.unit n).1
    have hd := p.denom_pos n
    have ht := tail_pos n
    by_cases hz : x = 0
    · subst x; grind
    · have hz' : x < 0 := Rat.lt_of_le_of_ne h hz
      have := Rat.mul_lt_mul_of_pos_right hz'
        (show 0 < p.partialSum false n + tail n by grind)
      grind
  | inr h =>
    have hpos : 0 < x+1 := by grind
    have he : 0 < (p.partialSum true n - x*b) / (x+1) :=
      (Rat.lt_div_iff hpos).mpr (by grind)
    obtain ⟨m, hm⟩ := tail_small _ he
    let L := n+m
    have ht' := (Rat.lt_div_iff hpos).mp (hm L (by unfold L; omega))
    have hg := p.partial_mono (show n ≤ L by unfold L; omega) true
    have h1 := Rat.mul_le_mul_of_nonneg_left (hu L) h
    have h2 := tail_pos L
    have h3 := p.denom_pos L
    refine ⟨L, (Rat.lt_div_iff (by grind)).mpr ?_⟩
    grind

end Params


def rho := (slack*slack)⁻¹
def loss := rho - 1 + eps

theorem slack_pos : 0 < slack := by decide +kernel
theorem rho_ge : 1 ≤ rho := by decide +kernel
theorem loss_pos : 0 ≤ loss := by decide +kernel
theorem loss_small : 1/100000 + 2*loss < 17/1000000 := by decide +kernel

private theorem two_weights {a b u v : Nat} (ha : 20 ≤ a) (hu : 20 ≤ u)
    (hab : a ≤ b) (huv : u ≤ v) :
    recip a * recip u ≤ recip b * recip v ∧
    recip b * recip v ≤ rho * (recip a * recip u) := by
  have x := slack_pair ha hab
  have y := slack_pair hu huv
  refine ⟨prod_le (recip_nn _) (recip_nn _) x.1 y.1, ?_⟩
  have sp := Rat.le_of_lt slack_pos
  have z := prod_le (Rat.mul_nonneg sp (recip_nn _)) (Rat.mul_nonneg sp (recip_nn _))
    x.2 y.2
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos slack_pos slack_pos)
  rw [← Rat.mul_assoc _ rho, show slack*slack*rho = 1 by decide +kernel, Rat.one_mul]
  grind

structure Shift (a b a' b' : Rat) : Prop where
  bd : b ≤ b'
  bu : b' ≤ rho * b
  ad : a - eps * b ≤ a'
  au : a' - eps * b' ≤ rho * a

private theorem local_shift {b b' f f' : Rat} (hb : 0 ≤ b) (hf : 0 ≤ f) (hg : 0 ≤ f')
    (h : b ≤ b') (hu : b' ≤ rho * b) (ht : f' ≤ f + eps) (hl : f ≤ f' + eps) :
    Shift (b*f) b (b'*f') b' := by
  refine ⟨h,hu,?_,?_⟩
  · have h1 := Rat.mul_le_mul_of_nonneg_left hl hb
    have h2 := Rat.mul_le_mul_of_nonneg_right h hg
    grind
  · have h1 := Rat.mul_le_mul_of_nonneg_left ht (Rat.le_trans hb h)
    have h2 := Rat.mul_le_mul_of_nonneg_right hu hf
    grind

private theorem shift_sum (xs : List α) {a b a' b' : α → Rat}
    (h : ∀ i ∈ xs, Shift (a i) (b i) (a' i) (b' i)) :
    Shift (sum xs a) (sum xs b) (sum xs a') (sum xs b') := by
  constructor
  · exact sum_mono xs fun i hi => (h i hi).bd
  · rw [← sum_left]
    exact sum_mono xs fun i hi => (h i hi).bu
  · rw [← sum_left, ← sum_sub]
    exact sum_mono xs fun i hi => (h i hi).ad
  · rw [← sum_left, ← sum_left, ← sum_sub]
    exact sum_mono xs fun i hi => (h i hi).au

private theorem signed6 (i : Int) (hi : i ∈ signed 6) : -6 ≤ i ∧ i ≤ 6 := by
  simp only [signed, List.mem_cons, List.not_mem_nil, or_false] at hi
  omega

def centered (s d : Nat) (hs : s ≤ 1) : Params := ⟨s,0,d,hs,Nat.zero_le _⟩

private theorem cell_shift {s : Nat} (hs : s ≤ 1) {d : Nat} (hd : 32 ≤ d)
    (i j u v : Int) (hi : i ∈ signed 6) (hj : j ∈ signed 6)
    (hu : u ∈ signed 6) (hv : v ∈ signed 6) (b : Nat) :
    let p := centered s 32 hs
    let r := centered s d hs
    Shift (p.kernel true i j u v b) (p.kernel false i j u v b)
      (r.kernel true i j u v b) (r.kernel false i j u v b) := by
  let p := centered s 32 hs
  let r := centered s d hs
  have i' := signed6 i hi
  have j' := signed6 j hj
  have u' := signed6 u hu
  have v' := signed6 v hv
  have hp : p.ok i j ∧ p.ok u v := by unfold Params.ok p centered; dsimp; omega
  have hr : r.ok i j ∧ r.ok u v := by unfold Params.ok r centered; dsimp; omega
  have hq : 20 ≤ p.gap i j ∧ 20 ≤ p.gap u v ∧ p.gap i j ≤ r.gap i j ∧
      p.gap u v ≤ r.gap u v := by
    unfold Params.gap p r centered
    dsimp
    omega
  have hw := two_weights hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
  have hx := p.bare_nn i j u v b
  have h1 := Rat.mul_le_mul_of_nonneg_left hw.1 hx
  have h2 := Rat.mul_le_mul_of_nonneg_left hw.2 hx
  have hm : p.mass i j u v b ≤ r.mass i j u v b ∧
      r.mass i j u v b ≤ rho * p.mass i j u v b := by
    simp only [Params.mass, ite_eq_left hp, ite_eq_left hr]
    rw [show r.bare i j u v b = p.bare i j u v b from rfl]
    exact ⟨h1, Rat.le_trans h2 (by rw [← Rat.mul_assoc, Rat.mul_comm _ rho, Rat.mul_assoc]; exact Rat.le_refl)⟩
  let t := 2*(d-32)
  have hrr : 52 ≤ p.rows i j u v b ∧ r.rows i j u v b = p.rows i j u v b + t ∧
      r.cols j v b = p.cols j v b + t := by
    unfold Params.rows Params.cols Params.gap Params.k Params.h p r centered t
    dsimp
    omega
  have hF : r.F i j u v b ≤ p.F i j u v b + eps ∧
      p.F i j u v b ≤ r.F i j u v b + eps := by
    unfold Params.F
    rw [hrr.2.1,hrr.2.2]
    exact factor_shift _ _ _ _ hrr.1
  exact local_shift (p.mass_nn i j u v b) (factor_unit _ _ _).1 (factor_unit _ _ _).1
    hm.1 hm.2 hF.1 hF.2

theorem finite_shift {s : Nat} (hs : s ≤ 1) {d : Nat} (hd : 32 ≤ d) :
    let p := centered s 32 hs
    let r := centered s d hs
    Shift (p.partialSum true 6) (p.partialSum false 6)
      (r.partialSum true 6) (r.partialSum false 6) := by
  dsimp only
  unfold Params.partialSum box
  exact shift_sum _ fun i hi => shift_sum _ fun j hj => shift_sum _ fun u hu =>
    shift_sum _ fun v hv => shift_sum _ fun b _ => cell_shift hs hd i j u v hi hj hu hv b


private theorem compare_lower {a b a' b' t : Rat} (ha : 0 ≤ a) (hb : 0 < b)
    (hle : a ≤ b) (ht : 0 < t) (h : Shift a b a' b') :
    a / (b+t) ≤ a' / (b'+t) + loss := by
  have hb' := h.bd
  have hd : 0 < b+t := by grind
  have hd' : 0 < b'+t := by grind
  have hz : 0 ≤ a / (b+t) := by
    apply Rat.le_of_mul_le_mul_right _ hd
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hd), Rat.zero_mul]
    exact ha
  have hu : a / (b+t) ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ hd
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hd), Rat.one_mul]
    grind
  have h1 := Rat.mul_le_mul_of_nonneg_left h.bu hz
  have h2 := Rat.mul_le_mul_of_nonneg_left hu
    (Rat.mul_nonneg (show 0 ≤ rho-1 by have := rho_ge; grind) (Rat.le_of_lt hb))
  have h3 := Rat.mul_le_mul_of_nonneg_left (show b ≤ b'+t by grind) loss_pos
  have h4 := Rat.div_mul_cancel (a := a) (Rat.ne_of_gt hd)
  have h5 := h.ad
  apply Rat.le_of_mul_le_mul_right _ hd'
  rw [Rat.add_mul, Rat.div_mul_cancel (Rat.ne_of_gt hd')]
  unfold loss at h3 ⊢
  grind

private theorem compare_upper {a b a' b' t : Rat} (ha : 0 ≤ a) (hb : 0 < b)
    (hle : a ≤ b) (ht : 0 < t) (h : Shift a b a' b') :
    (a'+t) / b' ≤ (a+t) / b + loss := by
  have h0 := h.bd
  have hb' : 0 < b' := by grind
  have hz : 0 ≤ (a+t) / b := by
    apply Rat.le_of_mul_le_mul_right _ hb
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hb), Rat.zero_mul]
    grind
  have h1 := Rat.mul_le_mul_of_nonneg_left h0 hz
  have h2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hle h0)
    (show 0 ≤ rho-1 by have := rho_ge; grind)
  have h3 := h.au
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hb)] at h1
  apply Rat.le_of_mul_le_mul_right _ hb'
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hb')]
  unfold loss
  grind

theorem enclosure_shift {s : Nat} (hs : s ≤ 1) {d : Nat} (hd : 32 ≤ d) :
    let p := centered s 32 hs
    let r := centered s d hs
    p.lower 6 ≤ r.lower 6 + loss ∧ r.upper 6 ≤ p.upper 6 + loss := by
  have h := finite_shift hs hd
  have hu := (centered s 32 hs).unit 6
  have hp := (centered s 32 hs).denom_pos 6
  exact ⟨compare_lower hu.1 hp hu.2 (tail_pos 6) h, compare_upper hu.1 hp hu.2 (tail_pos 6) h⟩

def even (d : Nat) := centered 0 d (by decide)
def odd (d : Nat) := centered 1 d (by decide)

/-- Transfer from a comparison in the ungrouped 6-box at min(d,32).
The cut on the odd side has a rational upper endpoint whose translate
by 10^{-5} belongs to the even cut. -/
theorem transfer (d : Nat)
    (finite : (odd (min d 32)).upper 6 + 17/1000000 < (even (min d 32)).lower 6) :
    ∃ x : Rat, (∀ y, (odd d).meanCut y → y < x) ∧ (even d).meanCut (x + 1/100000) := by
  refine ⟨(odd d).upper 6, fun y hy => (odd d).upper_bound hy 6, (even d).lower_mem (L := 6) ?_⟩
  cases Nat.le_total d 32 with
  | inl h => rw [Nat.min_eq_left h] at finite; grind
  | inr h =>
    rw [Nat.min_eq_right h] at finite
    have he : (even 32).lower 6 ≤ (even d).lower 6 + loss :=
      (enclosure_shift (s := 0) (by decide) h).1
    have ho : (odd d).upper 6 ≤ (odd 32).upper 6 + loss :=
      (enclosure_shift (s := 1) (by decide) h).2
    have := loss_small
    grind


open Dicyclic.Bounds

theorem q_add (a b : Nat) : q (a+b) = q a * q b := by
  induction b with
  | zero => rw [Nat.add_zero, q_zero, Rat.mul_one]
  | succ b ih => rw [← Nat.add_assoc, q_step, ih, q_step b, Rat.mul_assoc]

theorem q_clear (n : Nat) : ((2^n : Nat) : Rat) * q n = 1 := by
  induction n with
  | zero => rw [q_zero]; decide +kernel
  | succ n ih =>
    rw [Nat.pow_succ, Rat.natCast_mul, Rat.natCast_ofNat, q_step]
    grind

theorem cast_minus {n a : Nat} (h : a ≤ n) : ((n-a : Nat) : Rat) = (n : Rat) - a := by
  have hi := congrArg (fun z : Nat => (z : Rat)) (Nat.sub_add_cancel h)
  simp only [Rat.natCast_add] at hi
  grind

private theorem tri_next (n : Nat) : tri (n+1) = tri n + (n+1) := by
  unfold tri
  rw [show (n+1)*(n+1+1) = n*(n+1)+(n+1)*2 by
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]; omega,
    Nat.add_mul_div_right _ _ (by decide)]

theorem P_clear (a : Nat) : (Bounds.odd a : Rat) * q (tri a) = P a := by
  induction a with
  | zero => rw [P]; decide +kernel
  | succ a ih =>
    rw [Bounds.odd, Rat.natCast_mul, cast_minus (show 1 ≤ 2^(a+1) from Nat.two_pow_pos _), Rat.natCast_ofNat,
      tri_next, q_add, P, ← ih]
    have := q_clear (a+1)
    grind

theorem odd_clear (a : Nat) : (Bounds.odd a : Rat) * (q (tri a) * recip a) = 1 := by
  rw [← Rat.mul_assoc, P_clear, recip]
  exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (P_pos a))

theorem hit_clear (r c : Nat) :
    (Bounds.hit r c : Rat) * q (r*c) = probability r c := by
  induction c generalizing r with
  | zero => cases r <;> rw [Bounds.hit, probability] <;> simp
  | succ c ih =>
    cases r with
    | zero => rw [Bounds.hit, probability]; simp
    | succ r =>
      have h2 : 2 ≤ 2^(r+1) := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ r+1 by omega)
      rw [Bounds.hit, Rat.natCast_add, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul,
        cast_minus h2, Rat.natCast_ofNat, probability, ← ih, ← ih,
        Nat.mul_succ, q_add]
      have h := q_clear ((r+1)*c)
      have h' := q_clear (r+1)
      have hc := q_clear c
      rw [Nat.succ_mul, q_add] at h ⊢
      rw [q_step] at h' ⊢
      grind


open Dicyclic.Bounds Dicyclic.Mixed

theorem clear_factor {a b c : Rat} (he : a * b = c) {x : Rat} (hx : b * x = 1) :
    a = c * x := by rw [← he, Rat.mul_assoc, hx, Rat.mul_one]

private theorem flag_scale {a g t e : Nat}
    (h : a * 2^e * Bounds.odd g = t * 2^(tri g)) :
    (a : Rat) = (t : Rat) * (q e * recip g) := by
  have hh := congrArg (fun n : Nat => (n : Rat)) h
  simp only [Rat.natCast_mul] at hh
  rw [Rat.mul_assoc] at hh
  have hf : ((2^e : Nat) : Rat) * (Bounds.odd g : Rat) *
      (q e * (q (tri g) * recip g)) = 1 := by
    have := odd_clear g
    have := q_clear e
    grind
  have he := clear_factor hh hf
  have hq := q_clear (tri g)
  grind

private theorem term_scale {a h k t u e : Nat}
    (hh : a * 2^e * Bounds.odd h * Bounds.odd k = t * u * 2^(tri h) * 2^(tri k)) :
    (a : Rat) = (t : Rat) * ((u : Rat) * q e * (recip h * recip k)) := by
  have he := congrArg (fun n : Nat => (n : Rat)) hh
  simp only [Rat.natCast_mul] at he
  rw [Rat.mul_assoc, Rat.mul_assoc] at he
  have hf : ((2^e : Nat) : Rat) * ((Bounds.odd h : Rat) * (Bounds.odd k : Rat)) *
      (q e * ((q (tri h) * recip h) * (q (tri k) * recip k))) = 1 := by
    have := odd_clear h
    have := odd_clear k
    have := q_clear e
    grind
  have hv := clear_factor he hf
  have := q_clear (tri h)
  have := q_clear (tri k)
  grind

private theorem mean_clear (k r c : Nat) :
    ((2^(r*c)+(2^k-1)*Bounds.hit r c : Nat) : Rat) * q (k+r*c) = factor k r c := by
  rw [Rat.natCast_add, Rat.natCast_mul, cast_minus (show 1 ≤ 2^k from Nat.two_pow_pos _),
    Rat.natCast_ofNat, q_add, factor, ← hit_clear]
  have := q_clear k
  have := q_clear (r*c)
  grind

def cell (s d p v t : Nat) (top : Bool) : Rat :=
  let h := t + (v-(12+s))
  let k := t + (12+s-v)
  let c := h+2*d
  let r := c+12+s-p
  q (h*k) * (recip h * recip k) * (if top then factor k r c else 1)

theorem cell_clear {s p v t : Nat} (d : Nat) (hs : s ≤ 1) (hv : v ≤ 24)
    (ht : t ≤ 6) (top : Bool) :
    (Mixed.term s d p v t top : Rat) = (Mixed.common d : Rat) * cell s d p v t top := by
  let h := t + (v-(12+s))
  let k := t + (12+s-v)
  let c := h+2*d
  let r := c+12+s-p
  have hx := Mixed.evaluated (p := p) d hs hv ht
  cases top with
  | false =>
    have hh : Mixed.term s d p v t false * 2^(h*k) * Bounds.odd h * Bounds.odd k =
        Mixed.common d * 1 * 2^(tri h) * 2^(tri k) := by rw [Nat.mul_one]; exact hx.2
    rw [term_scale hh, Rat.natCast_ofNat, Rat.one_mul]
    simp only [cell, Bool.false_eq_true, ↓reduceIte, Rat.mul_one]
    rfl
  | true =>
    have hh : Mixed.term s d p v t true * 2^(h*k+k+r*c) * Bounds.odd h * Bounds.odd k =
        Mixed.common d * (2^(r*c)+(2^k-1)*Bounds.hit r c) * 2^(tri h) * 2^(tri k) := hx.1
    rw [term_scale hh, Nat.add_assoc, q_add]
    change _ = (Mixed.common d : Rat) * (q (h*k) * (recip h * recip k) * factor k r c)
    rw [← mean_clear]
    grind

def offset (i : Nat) := (i : Int) - 6

def flag (s d i j : Nat) : Rat :=
  gauss (1-(s : Int)) (offset i) * gauss (1-(s : Int)) (offset j) * recip (d+j-i)

theorem flag_clear {s i j : Nat} (hs : s ≤ 1) (hi : i ≤ 12) (hj : j ≤ 12) (d : Nat) :
    (Mixed.wt s d i j : Rat) = (Mixed.amplitude d : Rat) * flag s d i j := by
  have e (m : Nat) (hm : m ≤ 12) :
      Mixed.energy s m = (offset m * (offset m + (1 - (s : Int)))).toNat := by
    have h := (Mixed.energy_exact hs hm).1
    unfold offset
    rw [← Int.add_sub_assoc, ← h, Int.toNat_natCast]
  rw [flag_scale (Mixed.wt_exact hs hi hj d), q_add, e i hi, e j hj]
  rfl


open Dicyclic.Bounds

def R (n : Nat) (f : Nat → Rat) := sum (List.range n) f

theorem R_zero (f : Nat → Rat) : R 0 f = 0 := rfl

theorem R_step (n : Nat) (f : Nat → Rat) : R (n+1) f = R n f + f n := by
  unfold R
  rw [List.range_succ]
  induction List.range n with
  | nil => simp only [sum, List.nil_append, Rat.zero_add, Rat.add_zero]
  | cons i xs ih => simp only [List.cons_append, sum]; rw [ih, Rat.add_assoc]

theorem R_cast (n : Nat) (f : Nat → Nat) :
    (Bounds.sigma n f : Rat) = R n (fun i => (f i : Rat)) := by
  induction n with
  | zero => rw [R_zero, Bounds.sigma]; decide +kernel
  | succ n ih => rw [R_step, Bounds.sigma, Rat.natCast_add, ih]

theorem R_ext (n : Nat) {f g : Nat → Rat} (h : ∀ i, i < n → f i = g i) : R n f = R n g := by
  apply Rat.le_antisymm
  · exact sum_mono _ fun i hi => by rw [h i (List.mem_range.mp hi)]; exact Rat.le_refl
  · exact sum_mono _ fun i hi => by rw [h i (List.mem_range.mp hi)]; exact Rat.le_refl

theorem R_add (n : Nat) (f g : Nat → Rat) :
    R n (fun i => f i + g i) = R n f + R n g := by
  induction n with
  | zero => simp only [R_zero, Rat.add_zero]
  | succ n ih => rw [R_step, R_step, R_step, ih]; grind

theorem R_left (n : Nat) (a : Rat) (f : Nat → Rat) :
    R n (fun i => a * f i) = a * R n f := sum_left _ _ _

theorem R_right (n : Nat) (a : Rat) (f : Nat → Rat) :
    R n (fun i => f i * a) = R n f * a := sum_right _ _ _

theorem R_nil (n : Nat) : R n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [R_step, ih, Rat.add_zero]

theorem R_swap (n m : Nat) (f : Nat → Nat → Rat) :
    R n (fun i => R m (fun j => f i j)) = R m (fun j => R n (fun i => f i j)) := by
  induction n with
  | zero => simp only [R_zero, R_nil]
  | succ n ih =>
    rw [R_step,ih]
    simp only [R_step (n := n), R_add]

theorem R_pad {n m : Nat} (h : n ≤ m) (f : Nat → Rat) :
    R n f = R m (fun i => if i < n then f i else 0) := by
  induction h with
  | refl => exact R_ext n fun i hi => by simp [hi]
  | @step m h ih => rw [R_step, ite_eq_right (Nat.not_lt_of_ge h), Rat.add_zero]; exact ih

theorem R_delta {n k : Nat} (h : k < n) (f : Nat → Rat) :
    R n (fun j => if j = k then f j else 0) = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [R_step]
    by_cases h0 : n = k
    · subst n
      rw [ite_eq_left rfl]
      have hz : R k (fun j => if j = k then f j else 0) = R k (fun _ => 0) :=
        R_ext k fun j hj => by rw [ite_eq_right (by omega)]
      rw [hz, R_nil, Rat.zero_add]
    · rw [ite_eq_right h0, ih (by omega), Rat.add_zero]

private theorem group_pair (f : Nat → Nat → Rat) (p : Nat) (hp : p < 25) :
    R 13 (fun i => R 13 (fun j => if p = i+j then f i j else 0)) =
      R (p+1) (fun i => if i ≤ 12 ∧ p-i ≤ 12 then f i (p-i) else 0) := by
  rw [R_pad (show 13 ≤ 25 by decide), R_pad (show p+1 ≤ 25 by omega)]
  apply R_ext; intro i hi
  by_cases ha : i ≤ 12 ∧ i ≤ p ∧ p-i ≤ 12
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    have hx : R 13 (fun j => if p = i+j then f i j else 0) =
        R 13 (fun j => if j = p-i then f i j else 0) := by
      apply R_ext; intro j _
      split <;> split <;> first | rfl | omega
    rw [hx, R_delta (by omega)]
  · by_cases he : i < 13
    · have hx : R 13 (fun j => if p = i+j then f i j else 0) = R 13 (fun _ => 0) :=
        R_ext 13 fun j hj => by rw [ite_eq_right (by omega)]
      rw [hx, R_nil, ite_eq_left he]
      split <;> first | rfl | split <;> first | rfl | omega
    · rw [ite_eq_right he]
      split <;> first | rfl | split <;> first | rfl | omega

theorem convolution (f : Nat → Nat → Rat) :
    R 13 (fun i => R 13 (fun j => f i j)) =
    R 25 (fun p => R (p+1) (fun i => if i ≤ 12 ∧ p-i ≤ 12 then f i (p-i) else 0)) := by
  calc
    _ = R 13 (fun i => R 13 fun j => R 25 fun p => if p = i+j then f i j else 0) := by
      apply R_ext; intro i hi
      apply R_ext; intro j hj
      exact (R_delta (show i+j < 25 by omega) (fun _ => f i j)).symm
    _ = R 13 (fun i => R 25 fun p => R 13 fun j => if p = i+j then f i j else 0) :=
      R_ext _ fun i _ => R_swap _ _ _
    _ = _ := by rw [R_swap]; exact R_ext _ (group_pair f)

theorem signed_align (f : Int → Rat) :
    sum (signed 6) f = R 13 (fun i => f (offset i)) := by
  rw [show signed 6 = [6,-6,5,-5,4,-4,3,-3,2,-2,1,-1,0] by decide +kernel]
  unfold R
  rw [show List.range 13 = [0,1,2,3,4,5,6,7,8,9,10,11,12] by decide +kernel]
  simp only [sum, offset]
  grind

theorem unsigned_align (f : Nat → Rat) : sum (unsigned 6) f = R 7 f := by
  rw [show unsigned 6 = [6,5,4,3,2,1,0] by decide +kernel]
  unfold R
  rw [show List.range 7 = [0,1,2,3,4,5,6] by decide +kernel]
  simp only [sum]
  grind


def pair (p : Nat) (f : Nat → Nat → Rat) :=
  R (p+1) (fun i => if i ≤ 12 ∧ p-i ≤ 12 then f i (p-i) else 0)

private theorem pair_swap (p m : Nat) (f : Nat → Nat → Nat → Rat) :
    pair p (fun i u => R m (fun j => f i u j)) =
      R m (fun j => pair p fun i u => f i u j) := by
  unfold pair
  rw [R_swap m]
  apply R_ext; intro i _
  by_cases h : i ≤ 12 ∧ p-i ≤ 12
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h, R_nil]

theorem box_groups (f : Kernel) :
    box 6 f = R 25 (fun p => R 25 (fun v =>
      pair p (fun i u => pair v (fun j w => R 7 fun b =>
        f (offset i) (offset j) (offset u) (offset w) b)))) := by
  let g := fun i j u w => R 7 fun b => f (offset i) (offset j) (offset u) (offset w) b
  have hx : box 6 f =
      R 13 (fun i => R 13 fun u => R 13 fun j => R 13 fun w => g i j u w) := by
    simp only [box, signed_align, unsigned_align, g]
    apply R_ext; intro i _
    rw [R_swap]
  rw [hx, convolution]
  apply R_ext; intro p _
  rw [← pair_swap]
  unfold pair
  apply R_ext; intro i _
  split
  · exact convolution _
  · rfl

open Dicyclic.Mixed

def admissible (d i j u w : Nat) := i ≤ d+j ∧ u ≤ d+w
instance (d i j u w : Nat) : Decidable (admissible d i j u w) := by
  unfold admissible; infer_instance

def unitCell (s d p v i j u w : Nat) (top : Bool) :=
  if admissible d i j u w then
    flag s d i j * flag s d u w * R 7 (fun b => cell s d p v b top)
  else 0

private theorem center_one {s i j u w b d : Nat} (hs : s ≤ 1)
    (ha : admissible d i j u w) (top : Bool) :
    (centered s d hs).kernel top (offset i) (offset j) (offset u) (offset w) b =
      flag s d i j * flag s d u w * cell s d (i+u) (j+w) b top := by
  let p := centered s d hs
  have hi : p.ok (offset i) (offset j) ∧ p.ok (offset u) (offset w) := by
    unfold Params.ok offset p centered
    dsimp
    unfold admissible at ha
    omega
  let h := b + (j+w-(12+s))
  let k := b + (12+s-(j+w))
  have hh : p.h (offset j) (offset w) b = h := by
    unfold Params.h offset p h centered; dsimp; omega
  have hk : p.k (offset j) (offset w) b = k := by
    unfold Params.k offset p k centered; dsimp; omega
  have hg (a z : Nat) : p.gap (offset a) (offset z) = d+z-a := by
    unfold Params.gap offset p centered; dsimp; omega
  have hr : p.rows (offset i) (offset j) (offset u) (offset w) b =
      h+2*d+12+s-(i+u) := by
    unfold Params.rows
    rw [hg,hg,hk]
    unfold h k
    unfold admissible at ha
    omega
  have hc : p.cols (offset j) (offset w) b = h+2*d := by
    unfold Params.cols
    rw [hh]
    rfl
  have hf : p.F (offset i) (offset j) (offset u) (offset w) b =
      factor k (h+2*d+12+s-(i+u)) (h+2*d) := by
    unfold Params.F
    rw [hr,hc,hk]
  change p.kernel _ _ _ _ _ _ = _
  have hA : p.A = 1-(s:Int) := rfl
  have hC : p.C = 1-(s:Int) := by simp only [Params.C, p, centered, Int.natCast_zero, Int.sub_zero]
  unfold Params.kernel Params.mass Params.bare flag cell
  rw [ite_eq_left hi, hh,hk,hg,hg,hf,hA,hC]
  dsimp only [h,k]
  cases top <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind

theorem center_group {s p v i j u w d : Nat} (hs : s ≤ 1)
    (hp : i+u = p) (hv : j+w = v) (top : Bool) :
    (R 7 fun b => (centered s d hs).kernel top (offset i) (offset j) (offset u) (offset w) b) =
      unitCell s d p v i j u w top := by
  subst p v
  unfold unitCell
  split
  next h =>
    rw [← R_left]
    exact R_ext _ fun b _ => center_one hs h top
  next h =>
    have hx : ¬ ((centered s d hs).ok (offset i) (offset j) ∧
        (centered s d hs).ok (offset u) (offset w)) := by
      unfold Params.ok offset centered
      dsimp
      unfold admissible at h; omega
    cases top <;> simp only [Params.kernel, Params.mass, ite_eq_right hx, Rat.zero_mul,
      Bool.false_eq_true, ↓reduceIte, R_nil]


open Dicyclic.Mixed Dicyclic.Bounds

theorem cast_cell_sum {s v : Nat} (hs : s ≤ 1) (hv : v ≤ 24) (d p : Nat) (top : Bool) :
    (Bounds.sigma 7 (fun b => Mixed.term s d p v b top) : Rat) =
      (Mixed.common d : Rat) * R 7 (fun b => cell s d p v b top) := by
  rw [R_cast, ← R_left]
  exact R_ext _ fun b hb => cell_clear d hs hv (by omega) top

private theorem scaled_block {s v : Nat} (hs : s ≤ 1) (hv : v ≤ 24) (d p : Nat) (top : Bool) :
    ((Mixed.block s d p v * Bounds.sigma 7 (fun b => Mixed.term s d p v b top) : Nat) : Rat) =
    (scaleD d : Rat) * pair p (fun i u =>
      pair v (fun j w => R 7 fun b =>
        (centered s d hs).kernel top (offset i) (offset j) (offset u) (offset w) b)) := by
  rw [Rat.natCast_mul, cast_cell_sum hs hv, Mixed.block, R_cast]
  unfold pair
  rw [← R_right, ← R_left (p+1)]
  apply R_ext; intro i hip
  split
  next hi =>
    rw [R_cast, ← R_right, ← R_left (v+1)]
    apply R_ext; intro j hjv
    have hx := center_group (d := d) hs (show i+(p-i) = p by omega) (show j+(v-j) = v by omega) top
    by_cases hj : j ≤ 12 ∧ v-j ≤ 12
    · simp only [ite_eq_left hj, hx]
      unfold unitCell
      by_cases ha : admissible d i j (p-i) (v-j)
      · have hall : j ≤ 12 ∧ v-j ≤ 12 ∧ i ≤ d+j ∧ p-i ≤ d+(v-j) :=
          ⟨hj.1,hj.2,ha⟩
        rw [ite_eq_left hall, ite_eq_left ha, Rat.natCast_mul, flag_clear hs hi.1 hj.1,
          flag_clear hs hi.2 hj.2, scaleD, Rat.natCast_mul, Rat.natCast_mul]
        grind
      · have hall : ¬(j ≤ 12 ∧ v-j ≤ 12 ∧ i ≤ d+j ∧ p-i ≤ d+(v-j)) :=
          fun h => ha h.2.2
        rw [ite_eq_right hall, ite_eq_right ha, Rat.natCast_ofNat, Rat.zero_mul, Rat.mul_zero]
    · have hall : ¬(j ≤ 12 ∧ v-j ≤ 12 ∧ i ≤ d+j ∧ p-i ≤ d+(v-j)) :=
        fun h => hj ⟨h.1,h.2.1⟩
      rw [ite_eq_right hall, ite_eq_right hj, Rat.natCast_ofNat, Rat.zero_mul, Rat.mul_zero]
  next => rw [Rat.natCast_ofNat, Rat.zero_mul, Rat.mul_zero]

/-- The checked integer sums use grouped coordinates. This identity
regroups the actual five-dimensional rational box for either numerator
or denominator, without any bound on d. -/
theorem series_clear {s : Nat} (hs : s ≤ 1) (d : Nat) (top : Bool) :
    (Mixed.series s d top : Rat) =
      (scaleD d : Rat) * (centered s d hs).partialSum top 6 := by
  rw [Mixed.series, R_cast, Params.partialSum, box_groups, ← R_left]
  apply R_ext; intro p _
  rw [R_cast, ← R_left]
  exact R_ext _ fun v hv => scaled_block hs (by omega) d p top

theorem error_clear (d : Nat) :
    (Mixed.errorD d : Rat) = (scaleD d : Rat) * Tails.tail 6 := by
  have hh := congrArg (fun z : Nat => (z : Rat)) (Mixed.tail_scaled d)
  simp only [Rat.natCast_mul] at hh
  have he := clear_factor hh (q_clear 49)
  rw [he]
  have h : ((512 : Nat) : Rat) * ((432*2^7+81 : Nat) : Rat) * q 49 = Tails.tail 6 :=
    by decide +kernel
  rw [← h]
  grind


open Dicyclic.Mixed

private theorem clear_gap {a b c d x : Rat} (hb : 0 < b) (hd : 0 < d)
    (h : 1000000 * ((x*c) * (x*b)) + 17 * ((x*b) * (x*d)) < 1000000 * ((x*a) * (x*d))) :
    c/d + 17/1000000 < a/b := by
  have xx : 0 ≤ x*x := by
    cases (Rat.le_total : 0 ≤ x ∨ x ≤ 0) with
    | inl hp => exact Rat.mul_nonneg hp hp
    | inr hp =>
      have hn : 0 ≤ -x := by grind
      have := Rat.mul_nonneg hn hn
      grind
  have ht : c*b + (17/1000000)*(b*d) < a*d := by
    apply Rat.lt_of_mul_lt_mul_right _ xx
    grind
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hb)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hb)]
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hd)
  have := Rat.div_mul_cancel (a := c) (Rat.ne_of_gt hd)
  grind

theorem finite_gap {d : Nat} (h : Mixed.gap d) :
    (odd d).upper 6 + 17/1000000 < (even d).lower 6 := by
  unfold Mixed.gap at h
  dsimp only at h
  have hc := Rat.natCast_lt_natCast.mpr h
  simp only [Rat.natCast_add,Rat.natCast_mul,show (10:Nat)^6 = 1000000 by decide,
    Rat.natCast_ofNat,series_clear (s := 0) (by decide),series_clear (s := 1) (by decide),
    error_clear] at hc
  have h0 := (even d).denom_pos 6
  have h1 := (odd d).denom_pos 6
  have ht := tail_pos 6
  have hbb : 0 < (even d).partialSum false 6 + Tails.tail 6 := by grind
  unfold Params.lower Params.upper
  apply clear_gap (x := (Mixed.scaleD d : Rat)) hbb h1
  unfold even odd
  simp only [Rat.mul_add] at hc ⊢
  exact hc

/-- The sole input is exactly the existing kernel certificate
`Dicyclic.Mixed.verified`. The conclusion concerns the infinite positive
series for every even multiplicity, including d > 32. -/
theorem all_even (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d) (d : Nat) :
    ∃ x : Rat, (∀ y, (odd d).meanCut y → y < x) ∧ (even d).meanCut (x + 1/100000) :=
  transfer d (finite_gap (verified (min d 32) (Nat.min_le_right _ _)))

end Dicyclic.Tails

end
section -- Variation

/-!
Uniform variation estimate for the positive series (§4). Integer offsets
follow Tails.Params. Common factors independent of all offsets cancel
from the normalized finite and limiting laws. The conditional event test
can be chosen separately for each subset of outcomes.
-/

namespace Dicyclic.Variation

set_option maxHeartbeats 600000
open Dicyclic.Tails

/-- Symmetric absolute error on rational quantities. -/
def Close (a b e : Rat) := a ≤ b+e ∧ b ≤ a+e

theorem Close.symm {a b e : Rat} (h : Close a b e) : Close b a e := ⟨h.2,h.1⟩

theorem Close.enlarge {a b e t : Rat} (h : Close a b e) (ht : e ≤ t) :
    Close a b t := by unfold Close at *; grind

theorem Close.scale {a b e t : Rat} (h : Close a b e) (ht : 0 ≤ t) :
    Close (t*a) (t*b) (t*e) := by
  have h1 := Rat.mul_le_mul_of_nonneg_left h.1 ht
  have h2 := Rat.mul_le_mul_of_nonneg_left h.2 ht
  unfold Close; grind

theorem Close.trans {a b c e f : Rat} (h : Close a b e) (g : Close b c f) :
    Close a c (e+f) := by unfold Close at *; grind

theorem Close.product {a b c d e f u v : Rat}
    (h : Close a b e) (g : Close c d f)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hu : c ≤ u) (hv : b ≤ v) (he : 0 ≤ e) (hf : 0 ≤ f) :
    Close (a*c) (b*d) (u*e + v*f) := by
  have h1 := (h.scale hc).enlarge (Rat.mul_le_mul_of_nonneg_right hu he)
  have h2 := (g.scale hb).enlarge (Rat.mul_le_mul_of_nonneg_right hv hf)
  rw [Rat.mul_comm c a, Rat.mul_comm c b] at h1
  exact h1.trans h2

theorem P_down {i j : Nat} (h : i ≤ j) : P i ≤ P j + q i := by
  have h1 := (P_relative h).1
  have h2 := Rat.mul_le_mul_of_nonneg_right (P_unit i).2 (q_nn i)
  have h3 := Rat.mul_nonneg (P_unit i).1 (q_nn j)
  grind

theorem P_close {i j : Nat} {z : Rat} (hi : q i ≤ z) (hj : q j ≤ z) :
    Close (P i) (P j) z := by
  unfold Close
  cases Nat.le_total i j with
  | inl h =>
    have h1 := P_down h
    have h2 := (P_relative h).2
    have h3 := q_nn i
    grind
  | inr h =>
    have h1 := P_down h
    have h2 := (P_relative h).2
    have h3 := q_nn j
    grind

theorem recip_ge (a : Nat) : 1 ≤ recip a := by
  apply Rat.le_of_mul_le_mul_left _ (P_pos a)
  rw [Rat.mul_one, recip, Rat.mul_inv_cancel _ (Rat.ne_of_gt (P_pos a))]
  exact (P_unit a).2

def ratio (i j : Nat) := P i * recip j
theorem ratio_nn (i j : Nat) : 0 ≤ ratio i j := Rat.mul_nonneg (P_unit i).1 (recip_nn j)
theorem ratio_le (i j : Nat) : ratio i j ≤ 4 := by
  have := prod_le (P_unit i).1 (recip_nn j) (P_unit i).2 (recip_bound j)
  rw [Rat.one_mul] at this
  exact this

theorem ratio_close {i j : Nat} {z : Rat} (hi : q i ≤ z) (hj : q j ≤ z) :
    Close (ratio i j) 1 (4*z) := by
  have hz := Rat.le_trans (q_nn i) hi
  have h := ((P_close hi hj).scale (recip_nn j)).enlarge
    (Rat.mul_le_mul_of_nonneg_right (recip_bound j) hz)
  rw [Rat.mul_comm _ (P i), recip, Rat.inv_mul_cancel _ (Rat.ne_of_gt (P_pos j))] at h
  exact h

/-- Exact cost of the four ratios after cancelling common products. -/
theorem joint_close {z : Rat} {a b c d e f g h : Nat}
    (ha : q a ≤ z) (hb : q b ≤ z) (hc : q c ≤ z) (hd : q d ≤ z)
    (he : q e ≤ z) (hf : q f ≤ z) (hg : q g ≤ z) (hh : q h ≤ z) :
    Close (ratio a b * (ratio c d * (ratio e f * ratio g h))) 1 (340*z) := by
  have hz := Rat.le_trans (q_nn a) ha
  have step {x y u v : Rat} (hx : Close x 1 u) (hy : Close y 1 v)
      (hn : 0 ≤ x) (hu : x ≤ 4) (he : 0 ≤ u) (hf : 0 ≤ v) :
      Close (x*y) 1 (u+4*v) := by
    have k := hy.product hx hn (by decide +kernel) hu (by decide +kernel : (1:Rat) ≤ 1) hf he
    rw [Rat.mul_comm y x, Rat.one_mul, Rat.one_mul, Rat.add_comm] at k
    exact k
  have h1 := step (ratio_close he hf) (ratio_close hg hh) (ratio_nn _ _) (ratio_le _ _)
    (by grind) (by grind)
  have h2 := step (ratio_close hc hd) h1 (ratio_nn _ _) (ratio_le _ _) (by grind) (by grind)
  have h3 := step (ratio_close ha hb) h2 (ratio_nn _ _) (ratio_le _ _) (by grind) (by grind)
  exact h3.enlarge (by grind)


/-- D controls all distances of large indices from n/2. -/
def D (i j u v : Int) (t : Nat) :=
  2 + 2*i.natAbs + 2*j.natAbs + 2*u.natAbs + 2*v.natAbs + t

def z (n d : Nat) := q (n/2) / q d

theorem z_pos (n d : Nat) : 0 < z n d :=
  (Rat.lt_div_iff (q_pos d)).mpr (by rw [Rat.zero_mul]; exact q_pos _)

theorem z_bound {i d n : Nat} (h : n/2 ≤ i+d) : q i ≤ z n d := by
  apply Rat.le_of_mul_le_mul_right _ (q_pos d)
  rw [z, Rat.div_mul_cancel (Rat.ne_of_gt (q_pos d)), ← q_add]
  exact q_mono h

def m (p : Params) := 2*p.d + p.e
def r (p : Params) (n : Nat) := n + m p
def B (p : Params) (n : Nat) (i : Int) : Int := ((r p n / 2 : Nat) : Int) + i
def C (p : Params) (n : Nat) (j : Int) : Int := ((r p n / 2 : Nat) : Int) + p.d + j

/-- Admissibility i ≤ d+j and u ≤ d+v is included in p.mass. -/
def valid (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :=
  0 ≤ B p n i ∧ 0 ≤ B p n u ∧
  (m p : Int) + p.h j v t ≤ C p n j ∧ (m p : Int) + p.h j v t ≤ C p n v ∧
  C p n j ≤ r p n ∧ C p n v ≤ r p n

instance (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :
    Decidable (valid p n i j u v t) := by unfold valid; infer_instance

def residual (p : Params) (n : Nat) (j v : Int) (t : Nat) :=
  (C p n j - m p - p.h j v t).toNat

def correction (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :=
  ratio n (B p n i).toNat *
    (ratio n (B p n u).toNat *
      (ratio (C p n j).toNat (residual p n j v t) *
        ratio (C p n v).toNat (residual p n v j t)))

theorem corr_nn (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :
    0 ≤ correction p n i j u v t := by
  unfold correction
  repeat' first | apply ratio_nn | apply Rat.mul_nonneg

theorem corr_pos (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :
    0 < correction p n i j u v t := by
  unfold correction ratio
  repeat' first | apply Rat.mul_pos | apply P_pos | apply recip_pos

theorem nearby (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :
    let err := z n (D i j u v t)
    q (B p n i).toNat ≤ err ∧ q (B p n u).toNat ≤ err ∧
    Close (correction p n i j u v t) 1 (340*err) := by
  have he := p.he
  dsimp only
  refine ⟨?_,?_,?_⟩
  · apply z_bound; unfold B r m D; omega -splitNatAbs
  · apply z_bound; unfold B r m D; omega -splitNatAbs
  · unfold correction
    apply joint_close
    all_goals apply z_bound
    all_goals simp only [residual, B, C, r, m, D, Params.h]
    all_goals omega -splitNatAbs

theorem outside {p : Params} {n : Nat} {i j u v : Int} {t : Nat}
    (h : ¬valid p n i j u v t) : 1 ≤ z n (D i j u v t) := by
  rw [← q_zero]
  apply z_bound
  have he := p.he
  unfold valid B C r m Params.h at h
  unfold D
  omega -splitNatAbs

/-- All potentially nonzero tuples fit in the radius-r box. -/
theorem in_box {p : Params} {n : Nat} {i j u v : Int} {t : Nat}
    (h : valid p n i j u v t) (h1 : p.ok i j) (h2 : p.ok u v) :
    i.natAbs ≤ r p n ∧ j.natAbs ≤ r p n ∧ u.natAbs ≤ r p n ∧ v.natAbs ≤ r p n ∧
      t ≤ r p n := by
  unfold valid B C r m Params.h at h
  unfold Params.ok at h1 h2
  unfold r m
  omega


def G (i : Int) := q i.natAbs

theorem Gs (n : Nat) : sum (signed n) G + 2*q n = 3 := by
  induction n with
  | zero => rw [signed, sum, sum]; decide +kernel
  | succ n ih =>
    rw [signed, sum, sum]
    have h1 : G (n+1) = q (n+1) := by unfold G; congr
    have h2 : G (-(n+1)) = q (n+1) := by unfold G; congr
    rw [h1,h2,q_step]
    grind

theorem Gu (n : Nat) : sum (unsigned n) q + q n = 2 := by
  induction n with
  | zero => rw [unsigned, sum, sum]; decide +kernel
  | succ n ih => rw [unsigned, sum, q_step]; grind

def geometric : Kernel := fun i j u v t => G i * (G j * (G u * (G v * q t)))

theorem geom_nn (i j u v : Int) (t : Nat) : 0 ≤ geometric i j u v t := by
  unfold geometric G
  repeat' first | apply q_nn | apply Rat.mul_nonneg

theorem geom_sum (n : Nat) : box n geometric ≤ 162 := by
  have h := Gs n
  have h' := Gu n
  have hn := q_nn n
  have hp : sum (signed n) G ≤ 3 := by grind
  have hu : sum (unsigned n) q ≤ 2 := by grind
  have h1 : 0 ≤ sum (signed n) G := sum_nonneg _ fun _ _ => q_nn _
  have h2 : 0 ≤ sum (unsigned n) q := sum_nonneg _ fun _ _ => q_nn _
  simp only [box, geometric, sum_left, sum_right]
  have f {x y : Rat} (hx : 0 ≤ x) (he : x ≤ y) :
      0 ≤ sum (signed n) G * x ∧ sum (signed n) G * x ≤ 3*y :=
    ⟨Rat.mul_nonneg h1 hx, prod_le h1 hx hp he⟩
  have z1 := f h2 hu
  have z2 := f z1.1 z1.2
  have z3 := f z2.1 z2.2
  exact Rat.le_trans (f z3.1 z3.2).2 (by decide +kernel)

private theorem sq (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem gaussian_geom {a : Int} (ha : -1 ≤ a) (hb : a ≤ 1) (i : Int) :
    gauss a i ≤ 16 * (q (2*i.natAbs) * G i) := by
  have he : 2*i.natAbs + i.natAbs ≤ (i*(i+a)).toNat + 4 := by
    have h : 3*(i.natAbs : Int) ≤ i*(i+a)+4 := by
      by_cases h : 0 ≤ i
      · have := Int.mul_le_mul_of_nonneg_left ha h
        have := sq (i-2)
        rw [Int.natAbs_of_nonneg h]
        grind
      · have := Int.mul_le_mul_of_nonneg_left hb (show 0 ≤ -i by omega)
        have := sq (i+2)
        rw [← Int.natAbs_neg i, Int.natAbs_of_nonneg (by omega)]
        grind
    omega
  have h := q_mono he
  rw [q_add, q_add, show q 4 = 1/16 by decide +kernel] at h
  unfold gauss G
  grind

theorem square_geom (t : Nat) : square t ≤ 2*(q t * q t) := by
  have he : t+t ≤ t*t+1 := by
    have := sq (t-1)
    have h : (t:Int)+t ≤ t*t+1 := by grind
    omega
  have h := q_mono he
  rw [q_add, q_add, show q 1 = 1/2 by decide +kernel] at h
  unfold square
  grind


/-- Summability with exponential slack, uniform over both lattice translates. -/
theorem tilted (p : Params) (i j u v : Int) (t : Nat) :
    p.mass i j u v t ≤ 134217728 * q (D i j u v t) * geometric i j u v t := by
  apply Rat.le_trans (p.mass_dom i j u v t)
  have h1 (x : Int) := gaussian_geom (a := p.A)
    (by unfold Params.A; have := p.hs; omega) (by unfold Params.A; omega) x
  have h2 (x : Int) := gaussian_geom (a := p.C)
    (by unfold Params.C; have := p.hs; have := p.he; omega) (by unfold Params.C; omega) x
  have h3 {x y a b : Rat} (hx : 0 ≤ x) (h : x ≤ a) (g : 0 ≤ y ∧ y ≤ b) :
      0 ≤ x*y ∧ x*y ≤ a*b := ⟨Rat.mul_nonneg hx g.1,prod_le hx g.1 h g.2⟩
  have hg (a k : Int) : 0 ≤ gauss a k := q_nn _
  have g1 := h3 (hg _ _) (h2 v) ⟨show 0 ≤ square t from q_nn _,square_geom t⟩
  have g2 := h3 (hg _ _) (h1 u) g1
  have g3 := h3 (hg _ _) (h2 j) g2
  have g4 := h3 (hg _ _) (h1 i) g3
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left g4.2 (by decide +kernel : (0:Rat) ≤ 256))
  unfold D geometric
  rw [q_add, q_add, q_add, q_add, q_add, show q 2 = 1/4 by decide +kernel]
  grind

def finiteWeight (p : Params) (n : Nat) : Kernel := fun i j u v t =>
  if valid p n i j u v t then p.mass i j u v t * correction p n i j u v t else 0

/-- Conditional expectations or indicator probabilities at each coordinate. -/
def Test (g : Kernel) := ∀ i j u v t, 0 ≤ g i j u v t ∧ g i j u v t ≤ 1

def Coupled (p : Params) (n : Nat) (g f : Kernel) : Prop :=
  ∀ i j u v t, valid p n i j u v t → p.ok i j → p.ok u v →
    Close (g i j u v t) (f i j u v t) (q (B p n i).toNat + q (B p n u).toNat)

def weightTest (w g : Kernel) : Kernel := fun i j u v t => w i j u v t * g i j u v t

def pointBound (n : Nat) := 134217728 * 342 * q (n/2)
def summed (n : Nat) := pointBound n * 162

theorem point_nn (n : Nat) : 0 ≤ pointBound n :=
  Rat.mul_nonneg (by decide +kernel) (q_nn _)

private theorem kernel_estimate {e c f g : Rat} (he : 0 ≤ e)
    (hc : Close c 1 (340*e)) (hg : 0 ≤ g ∧ g ≤ 1) (hgf : Close g f (2*e)) :
    Close (c*g) f (342*e) := by
  have h1 := hc.product hgf hg.1 (by decide +kernel) hg.2
    (by decide +kernel : (1:Rat) ≤ 1) (by grind) (by grind)
  rw [Rat.one_mul] at h1
  exact h1.enlarge (by grind)

theorem point_estimate {p : Params} {n : Nat} {g f : Kernel}
    (hg : Test g) (hf : Test f) (hgf : Coupled p n g f) (i j u v : Int) (t : Nat) :
    Close (weightTest (finiteWeight p n) g i j u v t)
      (weightTest p.mass f i j u v t) (pointBound n * geometric i j u v t) := by
  let e := z n (D i j u v t)
  have he := Rat.le_of_lt (z_pos n (D i j u v t))
  have hc : p.mass i j u v t * (342 * e) ≤ pointBound n * geometric i j u v t := by
    have hm := Rat.mul_le_mul_of_nonneg_right (tilted p i j u v t)
      (show 0 ≤ 342 * e from Rat.mul_nonneg (by decide +kernel) he)
    apply Rat.le_trans hm
    have hq : e * q (D i j u v t) = q (n/2) :=
      Rat.div_mul_cancel (Rat.ne_of_gt (q_pos _))
    unfold pointBound
    rw [← hq]
    grind
  apply Close.enlarge _ hc
  have hm := p.mass_nn i j u v t
  unfold weightTest finiteWeight
  split
  next hv =>
    by_cases hok : p.ok i j ∧ p.ok u v
    · have hh := nearby p n i j u v t
      have hq : q (B p n i).toNat + q (B p n u).toNat ≤ 2*e := by
        have h1 := hh.1
        have h2 := hh.2.1
        unfold e; grind
      have hu := (hgf i j u v t hv hok.1 hok.2).enlarge hq
      rw [Rat.mul_assoc]
      exact (kernel_estimate he hh.2.2 (hg i j u v t) hu).scale hm
    · simp only [Params.mass, ite_eq_right hok, Rat.zero_mul, Rat.add_zero, Close]
      exact ⟨Rat.le_refl,Rat.le_refl⟩
  next hv =>
    have ho : 1 ≤ e := outside hv
    have ht := hf i j u v t
    have hx : Close 0 (f i j u v t) (342 * e) := by unfold Close; grind
    have h := hx.scale hm
    rw [Rat.mul_zero] at h
    rw [Rat.zero_mul]
    exact h


theorem sum_add (xs : List α) (f g : α → Rat) :
    sum xs (fun i => f i + g i) = sum xs f + sum xs g := by
  induction xs with
  | nil => rw [sum, sum, sum, Rat.add_zero]
  | cons i xs ih => rw [sum,sum,sum,ih]; grind

theorem box_add (n : Nat) (f g : Kernel) :
    box n (fun i j u v t => f i j u v t + g i j u v t) = box n f + box n g := by
  simp only [box, sum_add]

theorem sum_close (L : Nat) {g f e : Kernel}
    (h : ∀ i j u v t, Close (g i j u v t) (f i j u v t) (e i j u v t)) :
    Close (box L g) (box L f) (box L e) := by
  constructor
  · rw [← box_add]
    exact box_cmp _ fun i _ j _ u _ v _ t _ => (h i j u v t).1
  · rw [← box_add]
    exact box_cmp _ fun i _ j _ u _ v _ t _ => (h i j u v t).2

theorem event_estimate {p : Params} {n : Nat} {g f : Kernel}
    (hg : Test g) (hf : Test f) (hgf : Coupled p n g f) (L : Nat) :
    Close (box L (weightTest (finiteWeight p n) g)) (box L (weightTest p.mass f)) (summed n) := by
  have h := sum_close L (e := fun i j u v t => pointBound n * geometric i j u v t)
    (point_estimate hg hf hgf)
  rw [box_left] at h
  exact h.enlarge (Rat.mul_le_mul_of_nonneg_left (geom_sum L) (point_nn n))

def one : Kernel := fun _ _ _ _ _ => 1

theorem one_test : Test one := fun _ _ _ _ _ => by unfold one; decide +kernel

theorem mass_estimate (p : Params) (n L : Nat) :
    Close (box L (finiteWeight p n)) (box L p.mass) (summed n) := by
  have hh : Coupled p n one one := by
    intro i j u v t _ _ _
    have h := q_nn (B p n i).toNat
    have h' := q_nn (B p n u).toNat
    unfold Close one
    grind
  have eq (w : Kernel) : weightTest w one = w := by
    funext i j u v t; rw [weightTest, one, Rat.mul_one]
  simpa only [eq] using event_estimate one_test one_test hh L

private theorem signed_mem (n : Nat) {i : Int} (hi : i ∈ signed n) :
    i.natAbs ≤ n := by
  induction n with
  | zero => simp only [signed,List.mem_singleton] at hi; omega
  | succ n ih =>
    simp only [signed, List.mem_cons] at hi
    rcases hi with rfl | rfl | h
    · omega
    · omega
    · exact Nat.le_succ_of_le (ih h)

private theorem unsigned_mem (n : Nat) {i : Nat} (hi : i ∈ unsigned n) :
    i ≤ n := by
  induction n with
  | zero => simp only [unsigned,List.mem_singleton] at hi; omega
  | succ n ih =>
    simp only [unsigned, List.mem_cons] at hi
    rcases hi with rfl | h
    · omega
    · exact Nat.le_succ_of_le (ih h)

private theorem sum_eq (xs : List α) {g f : α → Rat} (h : ∀ i ∈ xs, g i = f i) :
    sum xs g = sum xs f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [sum,sum,h a (by simp), ih fun i hi => h i (by simp [hi])]

theorem signed_cut {R L : Nat} (h : R ≤ L) (f : Int → Rat) :
    sum (signed L) (fun i => if i.natAbs ≤ R then f i else 0) = sum (signed R) f := by
  induction h with
  | refl => exact sum_eq _ fun i hi => ite_eq_left (signed_mem R hi)
  | @step L h ih =>
    have hL : R ≤ L := h
    rw [signed,sum,sum,ite_eq_right (by omega),ite_eq_right (by omega),ih,Rat.zero_add,Rat.zero_add]

theorem unsigned_cut {R L : Nat} (h : R ≤ L) (f : Nat → Rat) :
    sum (unsigned L) (fun i => if i ≤ R then f i else 0) = sum (unsigned R) f := by
  induction h with
  | refl => exact sum_eq _ fun i hi => ite_eq_left (unsigned_mem R hi)
  | @step L h ih =>
    rw [unsigned,sum,ite_eq_right (Nat.not_le_of_lt (Nat.lt_succ_of_le h)),ih,Rat.zero_add]

def mask (R : Nat) (f : Kernel) : Kernel := fun i j u v t =>
  if i.natAbs ≤ R then
    if j.natAbs ≤ R then
      if u.natAbs ≤ R then
        if v.natAbs ≤ R then
          if t ≤ R then f i j u v t else 0
        else 0
      else 0
    else 0
  else 0

theorem box_mask {R L : Nat} (h : R ≤ L) (f : Kernel) :
    box L (mask R f) = box R f := by
  have pull {α : Type} (xs : List α) (c : Prop) [Decidable c] (g : α → Rat) :
      sum xs (fun i => if c then g i else 0) = if c then sum xs g else 0 := by
    split
    next => rfl
    next =>
      induction xs with
      | nil => rfl
      | cons a xs ih => rw [sum,ih,Rat.add_zero]
  unfold box mask
  simp only [pull, unsigned_cut h, signed_cut h]


theorem support {p : Params} {n : Nat} (i j u v : Int) (t : Nat)
    (h : finiteWeight p n i j u v t ≠ 0) :
    i.natAbs ≤ r p n ∧ j.natAbs ≤ r p n ∧ u.natAbs ≤ r p n ∧ v.natAbs ≤ r p n ∧
      t ≤ r p n := by
  unfold finiteWeight Params.mass at h
  split at h
  next hv =>
    split at h
    next hi => exact in_box hv hi.1 hi.2
    next => rw [Rat.zero_mul] at h; contradiction
  next => contradiction

theorem finite_box {p : Params} {n L : Nat} (h : r p n ≤ L) (f : Kernel) :
    box L (weightTest (finiteWeight p n) f) = box (r p n) (weightTest (finiteWeight p n) f) := by
  rw [← box_mask h]
  apply congrArg (box L)
  funext i j u v t
  by_cases hx : finiteWeight p n i j u v t = 0
  · simp only [mask,weightTest,hx,Rat.zero_mul,ite_self]
  · obtain ⟨h1,h2,h3,h4,h5⟩ := support i j u v t hx
    simp only [mask,ite_eq_left h1,ite_eq_left h2,ite_eq_left h3,ite_eq_left h4,ite_eq_left h5]

theorem finite_box_mass {p : Params} {n L : Nat} (h : r p n ≤ L) :
    box L (finiteWeight p n) = box (r p n) (finiteWeight p n) := by
  have eq (w : Kernel) : weightTest w one = w := by
    funext i j u v t; rw [weightTest,one,Rat.mul_one]
  simpa only [eq] using finite_box h one

theorem weight_nn (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :
    0 ≤ finiteWeight p n i j u v t := by
  unfold finiteWeight
  split
  · exact Rat.mul_nonneg (p.mass_nn ..) (corr_nn ..)
  · exact Rat.le_refl

theorem zero_mass (p : Params) : 1 ≤ p.mass 0 0 0 0 0 := by
  have yes : p.ok 0 0 := by unfold Params.ok; omega
  have hh : p.h 0 0 0 = 0 := by unfold Params.h; omega
  have hx : p.mass 0 0 0 0 0 =
      (recip 0 * recip (p.k 0 0 0)) * (recip (p.gap 0 0) * recip (p.gap 0 0)) := by
    simp only [Params.mass, ite_eq_left (And.intro yes yes), Params.bare, gauss, hh,
      Int.zero_mul,Int.toNat_zero,Nat.zero_mul,q_zero,Rat.one_mul]
  have g {x y : Rat} (hx : 1 ≤ x) (hy : 1 ≤ y) : 1 ≤ x*y := by
    have h := prod_le (by decide +kernel : (0:Rat) ≤ 1) (by decide +kernel) hx hy
    rw [Rat.one_mul] at h
    exact h
  rw [hx]
  exact g (g (recip_ge _) (recip_ge _)) (g (recip_ge _) (recip_ge _))

theorem mass_lower (p : Params) (L : Nat) : 1 ≤ box L p.mass := by
  have h := box_mono (f := p.mass) (Nat.zero_le L) p.mass_nn
  apply Rat.le_trans _ h
  simp only [box,signed,unsigned,sum,Rat.add_zero]
  exact zero_mass p

theorem finite_pos (p : Params) {n : Nat} (hn : 2 ≤ n) (L : Nat) :
    0 < box L (finiteWeight p n) := by
  have h := box_mono (f := finiteWeight p n) (Nat.zero_le L) (weight_nn p n)
  have hz : 0 < box 0 (finiteWeight p n) := by
    have hv : valid p n 0 0 0 0 0 := by
      have he := p.he
      unfold valid B C Params.h r m
      omega
    simp only [box,signed,unsigned,sum,Rat.add_zero,finiteWeight,ite_eq_left hv]
    exact Rat.mul_pos (by have := zero_mass p; grind) (corr_pos ..)
  grind

theorem test_box {w f : Kernel} (hw : ∀ i j u v t, 0 ≤ w i j u v t) (hf : Test f) (L : Nat) :
    0 ≤ box L (weightTest w f) ∧ box L (weightTest w f) ≤ box L w := by
  constructor
  · exact sum_nonneg _ fun i _ => sum_nonneg _ fun j _ => sum_nonneg _ fun u _ =>
      sum_nonneg _ fun v _ => sum_nonneg _ fun t _ =>
        Rat.mul_nonneg (hw i j u v t) (hf i j u v t).1
  · apply box_cmp
    intro i _ j _ u _ v _ t _
    have h := Rat.mul_le_mul_of_nonneg_left (hf i j u v t).2 (hw i j u v t)
    rw [Rat.mul_one] at h
    exact h


def finiteMean (p : Params) (n : Nat) (g : Kernel) :=
  box (r p n) (weightTest (finiteWeight p n) g) / box (r p n) (finiteWeight p n)

/-- Infinite normalized positive series, tested against a conditional event. -/
def limitCut (p : Params) (f : Kernel) (y : Rat) :=
  ∃ L : Nat, ∃ b : Rat, 0 < b ∧ (∀ j, box j p.mass ≤ b) ∧
    y*b < box L (weightTest p.mass f)

/-- Absolute deviation at most e from x in terms of rational cuts. -/
def Within (cut : Rat → Prop) (x e : Rat) :=
  (∀ y, cut y → y < x + e) ∧ (∀ y, y < x-e → cut y)

theorem full_event (p : Params) (y : Rat) : limitCut p one y ↔ y < 1 := by
  have eq : weightTest p.mass one = p.mass := by
    funext i j u v t; rw [weightTest,one,Rat.mul_one]
  unfold limitCut
  rw [eq]
  constructor
  · rintro ⟨L,b,hb,hu,hy⟩
    have h := hu L
    apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hb)
    grind
  · intro hy
    obtain ⟨L,hL⟩ := tail_small (1-y) (by grind)
    have ht := hL L (Nat.le_refl _)
    have hm := mass_lower p L
    have hp := tail_pos L
    refine ⟨L,_,show 0 < box L p.mass + tail L by grind, p.all_boxes false L,?_⟩
    have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hy) (Rat.le_of_lt hp)
    have h2 := Rat.mul_le_mul_of_nonneg_right hm (show 0 ≤ 1-y by grind)
    grind

theorem event_mono {p : Params} {f : Kernel} (hf : Test f) {L R : Nat} (h : L ≤ R) :
    box L (weightTest p.mass f) ≤ box R (weightTest p.mass f) :=
  box_mono h fun i j u v t => Rat.mul_nonneg (p.mass_nn ..) (hf i j u v t).1

theorem finite_unit {p : Params} {n : Nat} {g : Kernel} (hn : 2 ≤ n) (hg : Test g) :
    0 ≤ finiteMean p n g ∧ finiteMean p n g ≤ 1 := by
  have hp := finite_pos p hn (r p n)
  have h := test_box (weight_nn p n) hg (r p n)
  unfold finiteMean
  constructor <;> apply Rat.le_of_mul_le_mul_right _ hp <;>
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)] <;> grind

private theorem normalized {a b c d e : Rat} (hb : 0 < b) (ha : 0 ≤ a ∧ a ≤ b)
    (h : Close a c e) (g : Close b d e) : Close (a/b*d) c (2*e) := by
  have hx : 0 ≤ a/b := by
    apply Rat.le_of_mul_le_mul_right _ hb
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hb), Rat.zero_mul]
    exact ha.1
  have hy : a/b ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ hb
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hb), Rat.one_mul]
    exact ha.2
  have he : 0 ≤ e := by unfold Close at h; grind
  have h1 := (g.symm.scale hx).enlarge (Rat.mul_le_mul_of_nonneg_right hy he)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hb), Rat.one_mul] at h1
  exact (h1.trans h).enlarge (by grind)

theorem large_box {p : Params} {n L : Nat} {g f : Kernel} (hn : 2 ≤ n)
    (hg : Test g) (hf : Test f) (hgf : Coupled p n g f) (hL : r p n ≤ L) :
    Close (finiteMean p n g * box L p.mass) (box L (weightTest p.mass f)) (2*summed n) := by
  have ha := event_estimate hg hf hgf L
  have hb := mass_estimate p n L
  rw [finite_box hL] at ha
  rw [finite_box_mass hL] at hb
  exact normalized (finite_pos p hn _) (test_box (weight_nn p n) hg _) ha hb

/-- Uniform in the number of short factors and in the chosen event.
The conditional discrepancy is the surjectivity-conditioning error.
The constant, while deliberately generous, is entirely explicit. -/
theorem uniform_tv {p : Params} {n : Nat} {g f : Kernel} (hn : 2 ≤ n)
    (hg : Test g) (hf : Test f) (hgf : Coupled p n g f) :
    Within (limitCut p f) (finiteMean p n g) (2*summed n) := by
  have hx := finite_unit (p := p) hn hg
  have he : 0 ≤ 2*summed n := Rat.mul_nonneg (by decide +kernel)
    (Rat.mul_nonneg (point_nn n) (by decide +kernel))
  constructor
  · rintro y ⟨j,b,hb,hu,hy⟩
    let L := r p n + j
    have h1 := (large_box hn hg hf hgf (L := L) (by unfold L; omega)).2
    have h2 := event_mono (p := p) hf (show j ≤ L by unfold L; omega)
    have h3 := Rat.mul_le_mul_of_nonneg_left (hu L) hx.1
    have h4 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (mass_lower p L) (hu L)) he
    apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hb)
    grind
  · intro y hy
    obtain ⟨j,hj⟩ := tail_small (finiteMean p n g - 2*summed n - y) (by grind)
    let L := r p n + j
    have ht := hj L (by unfold L; omega)
    have h1 := (large_box hn hg hf hgf (L := L) (by unfold L; omega)).1
    have h2 := mass_lower p L
    have hp := tail_pos L
    have h3 := Rat.mul_le_mul_of_nonneg_right (show y ≤ 1 by grind) (Rat.le_of_lt hp)
    have h4 := Rat.mul_le_mul_of_nonneg_right h2 (show 0 ≤ finiteMean p n g - y by grind)
    refine ⟨L, _, show 0 < box L p.mass + tail L by grind, p.all_boxes false L, ?_⟩
    grind

theorem geometric_rate (n : Nat) : 2*summed n = 14872398004224 * q (n/2) := by
  unfold summed pointBound; grind

theorem original (p : Params) : limitCut p p.F = p.meanCut := by rfl


/-- Extra finite factors in the two flag weights and intersection
distribution. Here a = c-m and a' = c'-m. -/
def flagFactor (n b c a : Nat) := P n * P c * recip a * recip (n-a) * recip b

def interFactor (n a a' h : Nat) :=
  P a * P (n-a) * P a' * P (n-a') * recip (a-h) * recip (a'-h) * recip n

theorem P_cancel (i : Nat) : P i * recip i = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt (P_pos _))

theorem cancel (n b c a b' c' a' h : Nat) :
    P n * (flagFactor n b c a * flagFactor n b' c' a' * interFactor n a a' h) =
      ratio n b * (ratio n b' * (ratio c (a-h) * ratio c' (a'-h))) := by
  unfold ratio flagFactor interFactor
  have := P_cancel n
  have := P_cancel a
  have := P_cancel a'
  have := P_cancel (n-a)
  have := P_cancel (n-a')
  grind

def a (p : Params) (n : Nat) (j : Int) := (C p n j - m p).toNat

theorem finite_formula (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :
    let f := flagFactor n (B p n i).toNat (C p n j).toNat (a p n j)
    let g := flagFactor n (B p n u).toNat (C p n v).toNat (a p n v)
    let h := interFactor n (a p n j) (a p n v) (p.h j v t)
    finiteWeight p n i j u v t =
      if valid p n i j u v t then p.mass i j u v t * (P n * (f*g*h)) else 0 := by
  dsimp only
  have he : p.h v j t = p.h j v t := by unfold Params.h; omega
  have h1 : residual p n j v t = a p n j - p.h j v t := by unfold residual a; omega
  have h2 : residual p n v j t = a p n v - p.h j v t := by unfold residual a; rw [he]; omega
  unfold finiteWeight correction
  rw [h1,h2,cancel]

theorem offset_id {p : Params} {n : Nat} (hs : r p n % 2 = p.s)
    {i j u v : Int} {t : Nat} (hv : valid p n i j u v t) (hi : p.ok i j) (hu : p.ok u v) :
    let a₁ := a p n j
    let a₂ := a p n v
    a₁ ≤ n ∧ a₂ ≤ n ∧ p.h j v t ≤ a₁ ∧ p.h j v t ≤ a₂ ∧
    p.k j v t + a₁ + a₂ = n + p.h j v t ∧
    (B p n i).toNat + p.gap i j = (C p n j).toNat ∧
    (B p n u).toNat + p.gap u v = (C p n v).toNat := by
  dsimp only
  unfold valid at hv
  unfold Params.ok at hi hu
  simp only [a,B,C,r,m,Params.gap,Params.h,Params.k] at *
  omega

theorem mean_error {p : Params} {n : Nat} {g : Kernel} (hn : 2 ≤ n)
    (hg : Test g) (hgf : Coupled p n g p.F) :
    Within p.meanCut (finiteMean p n g) (14872398004224 * q (n/2)) := by
  rw [← geometric_rate]
  exact uniform_tv hn hg (fun _ _ _ _ _ => factor_unit _ _ _) hgf


/-- Unnormalized probability at |h-k|=d and t=min(h,k). -/
def piTerm (d t : Nat) :=
  q (t*(t+d)) * (recip t * recip (t+d))

def piSum (d L : Nat) := sum (unsigned L) (piTerm d)

theorem pi_zero (d : Nat) : piTerm d 0 = recip d := by
  unfold piTerm
  rw [Nat.zero_mul, Nat.zero_add, q_zero, show recip 0 = 1 by decide +kernel,
    Rat.one_mul,Rat.one_mul]

theorem pi_nn (d t : Nat) : 0 ≤ piTerm d t :=
  Rat.mul_nonneg (q_nn _) (Rat.mul_nonneg (recip_nn _) (recip_nn _))

theorem pi_le (d t : Nat) : piTerm d t ≤ 16*q (t*(t+d)) := by
  have hu := prod_le (recip_nn _) (recip_nn _) (recip_bound t) (recip_bound (t+d))
  have h := Rat.mul_le_mul_of_nonneg_left hu (q_nn (t*(t+d)))
  unfold piTerm
  grind

theorem inv_step (a : Nat) : recip (a+1) * (1-q (a+1)) = recip a := by
  have h := P_cancel (a+1)
  have := P_cancel a
  rw [P] at h
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_left _ (P_pos a) <;> grind

theorem pi_shift (d t : Nat) :
    piTerm (d+1) t = piTerm d t * q t + piTerm d (t+1) * (1-q (t+1)) := by
  have h0 : t*(t+(d+1)) = t*(t+d)+t := by rw [← Nat.add_assoc, Nat.mul_succ]
  have h1 : (t+1)*(t+1+d) = t*(t+(d+1)) + (t+d+1) := by
    rw [Nat.succ_mul, show t+1+d = t+d+1 by omega, Nat.add_assoc]
  unfold piTerm
  rw [h1,h0,show t+1+d = t+d+1 by omega,show t+(d+1) = t+d+1 by omega,
    q_add _ (t+d+1),q_add _ t]
  have h := inv_step t
  have h' := inv_step (t+d)
  grind

theorem pi_step (d L : Nat) :
    piSum (d+1) L = piSum d L + piTerm d (L+1)*(1-q (L+1)) := by
  induction L with
  | zero =>
    simp only [piSum,unsigned,sum,Rat.add_zero]
    rw [pi_shift,q_zero,Rat.mul_one]
  | succ L ih =>
    have h (a : Nat) : piSum a (L+1) = piTerm a (L+1) + piSum a L := by
      unfold piSum; rw [unsigned,sum]
    rw [h,h,ih,pi_shift d (L+1)]
    grind

theorem pi_distance (d L a : Nat) :
    piSum d L ≤ piSum (d+a) L ∧
    piSum (d+a) L ≤ piSum d L + (a:Rat) * (16*q ((L+1)*(L+1))) := by
  induction a with
  | zero => simp only [Nat.add_zero,Rat.natCast_ofNat,Rat.zero_mul,Rat.add_zero]; exact ⟨Rat.le_refl,Rat.le_refl⟩
  | succ a ih =>
    have h : (L+1)*(L+1) ≤ (L+1)*(L+1+(d+a)) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    have hu := q_mono h
    have hb := pi_le (d+a) (L+1)
    have hn := pi_nn (d+a) (L+1)
    have h1 := Rat.mul_nonneg hn (q_nn (L+1))
    have h2 := Rat.mul_le_mul_of_nonneg_left (q_one (L+1)) hn
    rw [← Nat.add_assoc, pi_step, Rat.natCast_add, Rat.natCast_ofNat]
    grind

theorem pi_range (d L : Nat) :
    recip d ≤ piSum d L ∧ piSum d L ≤ recip d + 16 * q d * (1 - q L) := by
  induction L with
  | zero =>
    simp only [piSum,unsigned,sum,Rat.add_zero,pi_zero,q_zero]
    grind
  | succ L ih =>
    have h : d+(L+1) ≤ (L+1)*(L+1+d) := by rw [Nat.succ_mul]; omega
    have hu := q_mono h
    rw [q_add, q_step] at hu
    have hb := pi_le d (L+1)
    have hn := pi_nn d (L+1)
    have hh : piSum d (L+1) = piTerm d (L+1) + piSum d L := by
      unfold piSum; rw [unsigned,sum]
    rw [hh,q_step]
    grind


private theorem q_little (L : Nat) : (L : Rat) * q ((L+1)*(L+1)) ≤ q L := by
  have hp : L ≤ 2^L := by
    induction L with
    | zero => exact Nat.zero_le _
    | succ L ih =>
      have := Nat.two_pow_pos L
      rw [Nat.pow_succ]; omega
  have hs : L+L ≤ (L+1)*(L+1) := by rw [Nat.succ_mul,Nat.mul_succ]; omega
  have hq := q_mono hs
  rw [q_add] at hq
  apply Rat.le_trans (prod_le Rat.natCast_nonneg (q_nn _) (Rat.natCast_le_natCast.mpr hp) hq)
  rw [← Rat.mul_assoc, q_clear, Rat.one_mul]
  exact Rat.le_refl

theorem pi_close (d L : Nat) : Close (piSum d L) (recip L) (32*q L) := by
  have hh := pi_distance d L L
  have h1 := pi_range (d+L) L
  have h2 := recip_pair (show L ≤ d+L by omega)
  have h3 := Rat.mul_le_mul_of_nonneg_left (recip_bound (d+L)) (q_nn L)
  have h4 := q_little L
  have h5 := q_mono (show L ≤ d+L by omega)
  have h6 := Rat.mul_nonneg (q_nn (d+L)) (q_nn L)
  have h7 := q_nn L
  unfold Close
  grind

theorem pi_normalized (d L : Nat) : Close (P L * piSum d L) 1 (32*q L) := by
  have h := (pi_close d L).scale (P_unit L).1
  rw [P_cancel] at h
  have hx := Rat.mul_le_mul_of_nonneg_right (P_unit L).2
    (show 0 ≤ 32*q L by exact Rat.mul_nonneg (by decide +kernel) (q_nn _))
  rw [Rat.one_mul] at hx
  exact h.enlarge hx

theorem q_small (x : Rat) (hx : 0 < x) : ∃ L : Nat, ∀ n, L ≤ n → 32*q n < x := by
  let L := (32 / x).floor.toNat
  refine ⟨L, fun n hn => ?_⟩
  have hn' : ((32 / x).floor : Rat) ≤ n := by
    rw [← Rat.intCast_natCast, Rat.intCast_le_intCast]
    unfold L at hn
    omega
  have hf := Rat.lt_floor_add_one (32 / x)
  have h : 32 / x < (n : Rat) + 1 := by grind
  have hu := (Rat.div_lt_iff hx).mp h
  have h1 : q n * ((n : Rat)+1) ≤ 1 := by
    clear hn hn' h hu
    induction n with
    | zero => rw [q_zero]; decide +kernel
    | succ n ih =>
      have := q_one n
      rw [q_step,Rat.natCast_add,Rat.natCast_ofNat]
      grind
  have hpos : 0 ≤ (n : Rat)+1 := Rat.add_nonneg Rat.natCast_nonneg (by decide +kernel)
  apply Rat.lt_of_mul_lt_mul_right _ hpos
  grind

/-- The positive sum over h-k fixed is exactly 1/P∞, expressed by
equality of the lower cuts of the two increasing partial sequences. -/
theorem pi_mass (d : Nat) (x : Rat) :
    (∃ L, x < piSum d L) ↔ (∃ L, x < recip L) := by
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨n,hn⟩ := q_small (piSum d j - x) (by grind)
    let L := j+n
    have hm : piSum d j ≤ piSum d L :=
      unsigned_mono (Nat.le_add_right _ _) (pi_nn d)
    have he := (pi_close d L).1
    have hq := hn L (by unfold L; omega)
    exact ⟨L, by grind⟩
  · rintro ⟨j,hj⟩
    obtain ⟨n,hn⟩ := q_small (recip j - x) (by grind)
    let L := j+n
    have hm : recip j ≤ recip L := (recip_pair (Nat.le_add_right _ _)).1
    have he := (pi_close d L).2
    have hq := hn L (by unfold L; omega)
    exact ⟨L, by grind⟩

theorem pi_limit (d : Nat) (ε : Rat) (hε : 0 < ε) :
    ∃ N, ∀ L, N ≤ L → Close (P L * piSum d L) 1 ε := by
  obtain ⟨N,hN⟩ := q_small ε hε
  exact ⟨N,fun L hL => (pi_normalized d L).enlarge (Rat.le_of_lt (hN L hL))⟩

theorem pi_coordinate (p : Params) (j v : Int) (t : Nat) :
    piTerm (j+v-p.s-p.e).natAbs t =
      q (p.h j v t * p.k j v t) * (recip (p.h j v t) * recip (p.k j v t)) := by
  let d := j+v-p.s-p.e
  have hh : p.h j v t = t+d.natAbs ∧ p.k j v t = t ∨
      p.h j v t = t ∧ p.k j v t = t+d.natAbs := by
    unfold Params.h Params.k d
    omega
  change piTerm d.natAbs _ = _
  unfold piTerm
  rcases hh with ⟨h,k⟩ | ⟨h,k⟩
  · rw [h,k,Nat.mul_comm t, Rat.mul_comm (recip t)]
  · rw [h,k]

end Dicyclic.Variation

end
section -- Newton

/-! Gaussian binomial expansion of the probability generating function.
The row recursion is [n+1,t] = 2^t [n,t] + [n,t-1]. -/
namespace Dicyclic.Newton
open Lean.Grind
variable {R : Type} [CommRing R]

def g : Nat → Nat → R
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, t+1 => (2:R)^(t+1) * g n (t+1) + g n t

theorem above (n t : Nat) (h : n < t) : (g n t : R) = 0 := by
  induction n generalizing t with
  | zero => cases t with
    | zero => omega
    | succ t => rfl
  | succ n ih => cases t with
    | zero => omega
    | succ t =>
      rw [g, ih (t+1) (by omega), ih t (by omega)]
      grind

def factor (z : R) : Nat → R
  | 0 => 1
  | t+1 => factor z t * (z - 2^t)

def eval (z : R) (n : Nat) : Nat → R
  | 0 => 0
  | t+1 => eval z n t + g n t * factor z t

theorem step (z : R) (n t : Nat) :
    eval z (n+1) (t+1) = z*eval z n t + 2^t * g n t * factor z t := by
  induction t with
  | zero => cases n <;> simp only [eval, g, factor] <;> grind
  | succ t ih =>
    rw [eval, ih, g, show eval z n (t+1) = eval z n t + g n t * factor z t by rfl, factor]
    grind

theorem expansion (z : R) (n : Nat) : eval z n (n+1) = z^n := by
  induction n with
  | zero => simp only [eval, g, factor]; grind
  | succ n ih =>
    rw [step z n (n+1), ih, above n (n+1) (by omega)]
    grind

end Dicyclic.Newton

end
section -- GaussianProducts

/-!
Product formulas for the binary incidence counts. The dimensions refer
to a quotient by an arbitrary common subspace, as in intersection_count.
The Gaussian coefficients are identified with the Newton basis and
the rational product factors used in the variation estimates.
-/
namespace Dicyclic.GaussianProducts

set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.Variation

private theorem absent {n k : Nat} (h : n < k) : Flags.gauss n k = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    cases n with
    | zero => simp [Flags.gauss]
    | succ n => rw [Flags.gauss,Nat.add_sub_cancel,ih (by omega)];simp

private theorem shift {n k : Nat} (h : k ≤ n) :
    Flags.gauss n (k+1) * (2^(k+1)-1) = Flags.gauss n k * (2^(n-k)-1) := by
  by_cases he : n=k
  · rw [he,absent (by omega : k < k+1),Nat.sub_self,Nat.pow_zero,
      Nat.sub_self,Nat.mul_zero,Nat.zero_mul]
  obtain _|n := n
  · omega
  obtain ⟨a,b⟩ := Flags.gaussian_rules n k (by omega)
  exact Eq.trans a b

theorem pascal (n k : Nat) :
    Flags.gauss (n+1) (k+1) = 2^(k+1)*Flags.gauss n (k+1) + Flags.gauss n k := by
  by_cases h : k ≤ n
  · apply Nat.eq_of_mul_eq_mul_right (Flags.two_lt k)
    rw [(Flags.gaussian_rules n k h).1,Nat.add_mul,Nat.mul_assoc,shift h]
    have e : 2^(n+1)-1 = 2^(k+1)*(2^(n-k)-1) + (2^(k+1)-1) := by
      rw [Nat.mul_sub,Nat.mul_one,← Nat.pow_add,show k+1+(n-k) = n+1 by omega]
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ n+1 by omega)
      have := Nat.two_pow_pos (k+1)
      omega
    rw [e]
    grind
  rw [absent (by omega : n+1 < k+1),absent (by omega : n < k+1),absent (by omega : n < k),
    Nat.mul_zero,Nat.add_zero]

theorem newton (n k : Nat) : (Newton.g n k : Rat) = (Flags.gauss n k : Rat) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [Newton.g,Flags.gauss]
    | succ k => rw [absent (by omega : 0 < k+1),Newton.g,Rat.natCast_ofNat]
  | succ n ih =>
    cases k with
    | zero => simp [Newton.g,Flags.gauss]
    | succ k =>
      rw [Newton.g,ih,ih,pascal,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat]


private theorem reduce_odd (n : Nat) : ((2^n-1 : Nat) : Rat) * q n = 1 - q n := by
  rw [cast_minus (show 1 ≤ 2^n from Nat.two_pow_pos _),Rat.natCast_ofNat]
  have := q_clear n
  grind

theorem scaled {n k : Nat} (h : k ≤ n) :
    (Flags.gauss n k : Rat) * q (k*(n-k)) = P n * recip k * recip (n-k) := by
  induction k generalizing n with
  | zero =>
    rw [Flags.gauss,Nat.zero_mul,Nat.sub_zero,Rat.natCast_ofNat,q_zero,
      show recip 0 = 1 by decide +kernel,Rat.mul_one,Rat.mul_one,P_cancel]
  | succ k ih =>
    obtain _|n := n
    · omega
    have hk : k ≤ n := by omega
    have e := congrArg (fun a : Nat => (a : Rat)) (Flags.gaussian_rules n k hk).1
    rw [Rat.natCast_mul,Rat.natCast_mul] at e
    have hq : q ((k+1)*(n-k)) * q (k+1) = q (k*(n-k)) * q (n+1) := by
      rw [← q_add,← q_add,Nat.succ_mul,show k*(n-k)+(n-k)+(k+1)=k*(n-k)+(n+1) by omega]
    have aux : (Flags.gauss (n+1) (k+1) : Rat) * q ((k+1)*(n-k)) * (1 - q (k+1)) =
        P n * recip k * recip (n-k) * (1 - q (n+1)) := by
      rw [← ih hk,← reduce_odd,← reduce_odd]
      grind
    have hh : 0 < 1-q (k+1) := by
      rw [q_step]
      have := q_one k
      grind
    rw [Nat.add_sub_add_right,P]
    have := inv_step k
    apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ hh <;> rw [aux,← this] <;> grind

theorem product {n k : Nat} (h : k ≤ n) :
    (Flags.gauss n k : Rat) = (2:Rat)^(k*(n-k)) * (P n * recip k * recip (n-k)) := by
  rw [← scaled h]
  have hq := q_clear (k*(n-k))
  rw [Rat.natCast_pow,Rat.natCast_ofNat] at hq
  grind

theorem positive {n k : Nat} (h : k ≤ n) : 0 < (Flags.gauss n k : Rat) := by
  rw [product h]
  exact Rat.mul_pos (Rat.pow_pos (by decide +kernel))
    (Rat.mul_pos (Rat.mul_pos (P_pos _) (recip_pos _)) (recip_pos _))


def ways (n a b h : Nat) : Nat :=
  Flags.gauss a h * Flags.gauss (n-a) (b-h) * 2^((a-h)*(b-h))

def chance (n a b h : Nat) : Rat :=
  (ways n a b h : Rat) / (Flags.gauss n b : Rat)

theorem exponent {n a b h : Nat} (ha : h ≤ a) (hb : h ≤ b)
    (ar : a ≤ n) (br : b-h ≤ n-a) :
    b*(n-b) = h*(a-h) + (b-h)*(n-a-(b-h)) + (a-h)*(b-h) + h*(n-a-(b-h)) := by
  have hx : n-b = (a-h)+(n-a-(b-h)) := by omega
  rw [hx]
  have hh : b = h + (b-h) := by omega
  conv => lhs; lhs; rw [hh]
  grind

theorem numerator {n a b h : Nat} (ha : h ≤ a) (hb : h ≤ b)
    (ar : a ≤ n) (br : b-h ≤ n-a) :
    (ways n a b h : Rat) * q (b*(n-b)) =
      q (h*(n-a-(b-h))) * (P a * recip h * recip (a-h)) *
        (P (n-a) * recip (b-h) * recip (n-a-(b-h))) := by
  rw [ways,Rat.natCast_mul,Rat.natCast_mul,exponent ha hb ar br,
    q_add,q_add,q_add,← scaled ha,← scaled br]
  have he := q_clear ((a-h)*(b-h))
  rw [show (Flags.gauss a h : Rat) * (Flags.gauss (n-a) (b-h) : Rat) *
    ((2^((a-h)*(b-h)) : Nat) : Rat) *
    (q (h*(a-h)) * q ((b-h)*(n-a-(b-h))) * q ((a-h)*(b-h)) * q (h*(n-a-(b-h)))) =
    q (h*(n-a-(b-h))) * ((Flags.gauss a h : Rat) * q (h*(a-h))) *
    ((Flags.gauss (n-a) (b-h) : Rat) * q ((b-h)*(n-a-(b-h)))) *
    (((2^((a-h)*(b-h)) : Nat) : Rat) * q ((a-h)*(b-h))) by grind,he,Rat.mul_one]

theorem intersection {n a b h : Nat} (ha : h ≤ a) (hb : h ≤ b)
    (ar : a ≤ n) (br : b-h ≤ n-a) :
    chance n a b h =
      q (h*(n-a-(b-h))) * (recip h * recip (n-a-(b-h))) * interFactor n a b h := by
  have x : b ≤ n := by omega
  have hh : 0 < (Flags.gauss n b : Rat) * q (b*(n-b)) := Rat.mul_pos (positive x) (q_pos _)
  have hx : chance n a b h * ((Flags.gauss n b : Rat) * q (b*(n-b))) =
       (ways n a b h : Rat) * q (b*(n-b)) := by
    rw [chance,← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt (positive x))]
  have h₁ := P_cancel n
  have h₂ := P_cancel b
  have h₃ := P_cancel (n-b)
  have ht : P b * P (n-b) * recip n * (P n * recip b * recip (n-b)) = 1 := by
    rw [show P b * P (n-b) * recip n * (P n * recip b * recip (n-b)) =
      (P b * recip b) * (P (n-b) * recip (n-b)) * (P n * recip n) by grind,
      h₁,h₂,h₃,Rat.one_mul,Rat.one_mul]
  have he : (q (h*(n-a-(b-h))) * (recip h * recip (n-a-(b-h))) * interFactor n a b h) *
      (P n * recip b * recip (n-b)) =
      q (h*(n-a-(b-h))) * (P a * recip h * recip (a-h)) *
        (P (n-a) * recip (b-h) * recip (n-a-(b-h))) := by
    conv => rhs; rw [← Rat.mul_one (q _ * _ * _),← ht]
    unfold interFactor
    grind
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ hh <;>
    rw [hx,scaled x,numerator ha hb ar br,he] <;> exact Rat.le_refl


/-- Rational form of the lift-weighted, coset-weighted flag count.
The last factor is retained at fixed flag gap. -/
theorem flag {n a b c : Nat} (ha : a ≤ n) (hb : b ≤ c) (z : Nat) :
    ((Flags.gauss n a * Flags.gauss c b * 2^z : Nat) : Rat) *
    q (a*(n-a)+b*(c-b)+z) = flagFactor n b c a * recip (c-b) := by
  rw [Rat.natCast_mul,Rat.natCast_mul,q_add,q_add]
  have h := q_clear z
  have hh : flagFactor n b c a * recip (c-b) =
      ((Flags.gauss n a : Rat) * q (a*(n-a))) * ((Flags.gauss c b : Rat) * q (b*(c-b))) := by
    rw [scaled ha,scaled hb,flagFactor]
    grind
  rw [hh]
  grind

def incl (n t a : Nat) : Rat := (Flags.gauss (n-t) a : Rat) / (Flags.gauss n a : Rat)

def supCount (n t a b : Nat) : Rat := (Flags.gauss n t : Rat) * incl n t a * incl n t b

theorem inclusion {n t a : Nat} (ht : t ≤ n) (ha : a ≤ n-t) :
    incl n t a = q (a*t) * ratio (n-t) n * ratio (n-a) (n-t-a) := by
  have hn : a ≤ n := by omega
  have hh : 0 < (Flags.gauss n a : Rat) * q (a*(n-a)) :=
    Rat.mul_pos (positive hn) (q_pos _)
  have hx : incl n t a * ((Flags.gauss n a : Rat) * q (a*(n-a))) =
      P (n-t) * recip a * recip (n-t-a) * q (a*t) := by
    rw [incl,← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt (positive hn)),
      show a*(n-a)=a*(n-t-a)+a*t by rw [← Nat.mul_add,show n-t-a+t=n-a by omega],
      q_add,← Rat.mul_assoc,scaled ha]
  have he : q (a*t) * ratio (n-t) n * ratio (n-a) (n-t-a) * (P n * recip a * recip (n-a)) =
      P (n-t) * recip a * recip (n-t-a) * q (a*t) := by
    conv => rhs; rw [← Rat.mul_one (_ * q _),← P_cancel n,← Rat.mul_one (_ * q _),← P_cancel (n-a)]
    unfold ratio
    grind
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ hh <;>
    rw [hx,scaled hn,he] <;> exact Rat.le_refl

theorem superspace {n t a b : Nat} (ht : t ≤ n) (ha : a ≤ n-t) (hb : b ≤ n-t) :
    supCount n t a b * q (t*(n-t)) =
      q (t*(a+b)) * recip t * ratio (n-t) n * ratio (n-a) (n-t-a) * ratio (n-b) (n-t-b) := by
  have he : P n * recip t * recip (n-t) * ratio (n-t) n = recip t := by
    unfold ratio
    have := P_cancel n
    have := P_cancel (n-t)
    grind
  have hh : (Flags.gauss n t : Rat) * q (t*(n-t)) * ratio (n-t) n = recip t :=
    by rw [scaled ht,he]
  rw [supCount,inclusion ht ha,inclusion ht hb, Nat.mul_add,Nat.mul_comm t a,Nat.mul_comm t b,
    q_add,← hh]
  grind


open Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts Dicyclic.OrderTypes Dicyclic.Types
open Lean.Grind Dicyclic.Flags

/-- Exact conditional probability in the actual finite incidence model. -/
theorem conditional {A : Type} [IntModule A] (d : Domain A) {E V T : A → Prop}
    (e : Base E) (v : Base V) (t : Base T) (ev : ∀ x, E x → V x)
    (vt : ∀ x, V x → T x) (wt : ∀ x, T x → W x) {r a b h : Nat}
    (ha : h ≤ a) (hb : h ≤ b) (ar : a ≤ r) (br : b-h ≤ r-a)
    (sv : sz d V = 2^a * sz d E) (st : sz d T = 2^r * sz d E) :
    (sz (predicates d) (fun U => Flags.subs d E T (2^b * sz d E) U ∧
       sz d (meet U V) = 2^h * sz d E) : Rat) /
      (sz (predicates d) (Flags.subs d E T (2^b * sz d E)) : Rat) =
    q (h*(r-a-(b-h))) * (recip h * recip (r-a-(b-h))) * interFactor r a b h := by
  rw [Flags.intersection_count d e v t ev vt wt ha hb ar br sv st,
    Flags.subspace_count d e t wt (fun x hx => vt _ (ev x hx)) (by omega : b ≤ r) st]
  exact intersection ha hb ar br


end Dicyclic.GaussianProducts

end
section -- MomentLaw

/-!
Moment determinacy for the binary Gaussian coefficients. Interpolate
the point indicators by taking coefficients of the finite Newton
polynomials. The residual is controlled by one higher Gaussian moment.
All expectations are finite rational expectations and real limits are
represented by Cauchy sequences and their lower cuts.
-/
namespace Dicyclic.MomentLaw
set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.Variation Dicyclic.Newton

def prev (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | k+1 => f k

def point (n k : Nat) : Rat := if n = k then 1 else 0

/-- Coefficient of z^k in the product of (z - 2^j) for j < t. -/
def basis : Nat → Nat → Rat
  | 0 => point 0
  | t+1 => fun k => prev (basis t) k - 2^t * basis t k

/-- Newton series through t-1, coefficient of z^k. -/
def poly (n : Nat) : Nat → Nat → Rat
  | 0 => fun _ => 0
  | t+1 => fun k => poly n t k + g n t * basis t k

theorem poly_next (n t k : Nat) : poly n (t+1) k = poly n t k + g n t * basis t k := rfl

theorem prev_poly (n t k : Nat) :
    prev (poly n (t+1)) k = prev (poly n t) k + g n t * prev (basis t) k := by
  cases k <;> simp only [prev, poly] <;> grind

theorem poly_step (n t k : Nat) :
    poly (n+1) (t+1) k = prev (poly n t) k + 2^t * g n t * basis t k := by
  induction t with
  | zero =>
    have e : (g n 0 : Rat) = 1 := by cases n <;> rfl
    rw [poly_next, g, e, Rat.pow_zero]
    have e' : prev (poly n 0) k = 0 := by cases k <;> rfl
    rw [e',poly];grind
  | succ t ih =>
    rw [poly_next,ih,prev_poly,g,basis]
    grind

theorem interpolate_step (n t k : Nat) :
    poly (n+1) (t+1) k = prev (poly n (t+1)) k - g n t * basis (t+1) k := by
  rw [poly_step,prev_poly,basis]
  grind

theorem poly_zero (t k : Nat) : poly 0 (t+1) k = point 0 k := by
  induction t with
  | zero => rw [poly,poly,g,basis];grind
  | succ t ih => rw [poly_next,ih,g];grind

def majorant (t : Nat) : Rat := (2:Rat)^(Bounds.tri t)

theorem pow_ge (t : Nat) : 1 ≤ (2:Rat)^t := by
  have h := Rat.natCast_le_natCast.mpr (show 1 ≤ 2^t from Nat.two_pow_pos _)
  rw [Rat.natCast_ofNat,Rat.natCast_pow,Rat.natCast_ofNat] at h
  exact h

theorem pow_nn (t : Nat) : 0 ≤ (2:Rat)^t :=
  Rat.le_trans (by decide +kernel) (pow_ge _)

theorem majorant_next (t : Nat) : majorant (t+1) = majorant t * 2^t * 2 := by
  have e : Bounds.tri (t+1) = Bounds.tri t + (t+1) := by
    unfold Bounds.tri
    rw [show (t+1)*(t+1+1)=t*(t+1)+(t+1)*2 by
      simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one];omega,
      Nat.add_mul_div_right _ _ (by decide)]
  unfold majorant
  rw [e,Lean.Grind.Semiring.pow_add,Rat.pow_succ,Rat.mul_assoc]

theorem g_nn (n t : Nat) : 0 ≤ (g n t : Rat) := by
  induction n generalizing t with
  | zero => cases t <;> rw [g] <;> decide +kernel
  | succ n ih =>
    cases t with
    | zero => rw [g];decide +kernel
    | succ t =>
      rw [g]
      exact Rat.add_nonneg (Rat.mul_nonneg (pow_nn _) (ih _)) (ih _)

theorem abs_basis (t k : Nat) : Close (basis t k) 0 (majorant t) := by
  induction t generalizing k with
  | zero =>
    have h : majorant 0 = 1 := by decide +kernel
    rw [h,basis]
    unfold Close point;split <;> grind
  | succ t ih =>
    have hn : 0 ≤ majorant t := pow_nn _
    have h1 : Close (prev (basis t) k) 0 (majorant t) := by
      cases k with
      | zero => rw [prev]; unfold Close;grind
      | succ k => exact ih k
    have h2 := (ih k).scale (pow_nn t)
    have h3 := Rat.mul_le_mul_of_nonneg_right (pow_ge t) hn
    rw [basis,majorant_next]
    unfold Close at *
    grind

theorem point_prev (n k : Nat) : point (n+1) k = prev (point n) k := by
  cases k <;> simp [point,prev]

theorem remainder (n t k : Nat) :
    Close (point n k) (poly n t k) (majorant t * g n t) := by
  cases t with
  | zero =>
    have e : (g n 0 : Rat) = 1 := by cases n <;> rfl
    rw [poly,e,show majorant 0 = 1 by decide +kernel]
    unfold Close point;split <;> grind
  | succ t =>
    induction n generalizing k with
    | zero => rw [poly_zero,g];unfold Close;grind
    | succ n ih =>
      have hn := Rat.mul_nonneg (show 0 ≤ majorant (t+1) from pow_nn _) (g_nn n (t+1))
      have h1 : Close (prev (point n) k) (prev (poly n (t+1)) k) (majorant (t+1)*g n (t+1)) := by
        cases k with
        | zero => rw [prev,prev];unfold Close;grind
        | succ k => exact ih k
      have h2 := (abs_basis (t+1) k).scale (g_nn n t)
      have h3 := Rat.mul_le_mul_of_nonneg_right (pow_ge (t+1)) hn
      rw [point_prev,interpolate_step,g]
      unfold Close at *
      grind


/-- Rational finite laws. Total mass one is unnecessary for uniqueness. -/
structure Law where
  radius : Nat
  w : Nat → Rat
  positive : ∀ i, 0 ≤ w i

namespace Law
variable (μ : Law)

def E (f : Nat → Rat) := sum (unsigned μ.radius) (fun i => μ.w i * f i)
def M (t : Nat) := μ.E (fun i => g i t)
def prob (k : Nat) := μ.E (fun i => point i k)
def approximation (t k : Nat) := μ.E (fun i => poly i t k)

theorem E_add (f h : Nat → Rat) : μ.E (fun i => f i + h i) = μ.E f + μ.E h := by
  simp only [E,Rat.mul_add,sum_add]

theorem E_mul (f : Nat → Rat) (c : Rat) : μ.E (fun i => f i * c) = μ.E f * c := by
  simp only [E,← Rat.mul_assoc,sum_right]

theorem E_mono {f h : Nat → Rat} (hf : ∀ i, f i ≤ h i) : μ.E f ≤ μ.E h :=
  sum_mono _ (fun i _ => Rat.mul_le_mul_of_nonneg_left (hf i) (μ.positive i))

theorem M_nn (t : Nat) : 0 ≤ μ.M t :=
  sum_nonneg _ fun i _ => Rat.mul_nonneg (μ.positive i) (g_nn i t)

theorem expected_error (t k : Nat) :
    Close (μ.prob k) (μ.approximation t k) (μ.M t * majorant t) := by
  unfold Close prob approximation M
  constructor
  · rw [← E_mul,← E_add]
    exact μ.E_mono (fun i => by rw [Rat.mul_comm _ (majorant t)]; exact (remainder i t k).1)
  · rw [← E_mul,← E_add]
    exact μ.E_mono (fun i => by rw [Rat.mul_comm _ (majorant t)]; exact (remainder i t k).2)

theorem approximation_step (t k : Nat) :
    μ.approximation (t+1) k = μ.approximation t k + μ.M t * basis t k := by
  unfold approximation M
  rw [← E_mul,← E_add]
  rfl

theorem approximation_zero (k : Nat) : μ.approximation 0 k = 0 := by
  unfold approximation E
  simp only [poly,Rat.mul_zero]
  induction unsigned μ.radius with
  | nil => rfl
  | cons a xs ih => rw [sum,Rat.zero_add,ih]

theorem coordinates (k : Nat) :
    μ.prob k = if k ≤ μ.radius then μ.w k else 0 := by
  unfold prob E point
  induction μ.radius with
  | zero =>
    rw [unsigned,sum,sum]
    dsimp only
    by_cases h : k=0
    · subst k;simp only [↓reduceIte,Rat.mul_one,Rat.add_zero,Nat.le_refl]
    · rw [ite_eq_right (by omega),ite_eq_right (by omega),Rat.mul_zero,Rat.add_zero]
  | succ n ih =>
    rw [unsigned,sum,ih]
    dsimp only
    by_cases h : k=n+1
    · subst k;rw [ite_eq_left rfl,ite_eq_right (by omega),ite_eq_left (by omega),Rat.mul_one,Rat.add_zero]
    · rw [ite_eq_right (by omega),Rat.mul_zero,Rat.zero_add]
      split <;> split <;> first | rfl | omega

end Law

def Together (f h : Nat → Rat) :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → Close (f n) (h n) ε

def Matched (μ ν : Nat → Law) := ∀ t, Together (fun n => (μ n).M t) (fun n => (ν n).M t)

theorem Together.add {f g h k : Nat → Rat} (hf : Together f g) (hh : Together h k) :
    Together (fun n => f n + h n) (fun n => g n + k n) := by
  intro ε he
  obtain ⟨N,hN⟩ := hf (ε/2) (by grind)
  obtain ⟨M,hM⟩ := hh (ε/2) (by grind)
  refine ⟨N+M,fun n hn => ?_⟩
  have h1 := hN n (by omega)
  have h2 := hM n (by omega)
  unfold Close at *;grind

theorem Together.mul {f g : Nat → Rat} (hf : Together f g) (c : Rat) :
    Together (fun n => f n*c) (fun n => g n*c) := by
  intro ε he
  cases (Rat.le_total : 0 ≤ c ∨ c ≤ 0) with
  | inl hc =>
    have hp : 0 < c+1 := by grind
    obtain ⟨N,hN⟩ := hf (ε/(c+1)) ((Rat.lt_div_iff hp).mpr (by grind))
    refine ⟨N,fun n hn => ?_⟩
    have h := (hN n hn).scale hc
    have hg := Rat.div_mul_cancel (a := ε) (Rat.ne_of_gt hp)
    have hb : 0 < ε/(c+1) := (Rat.lt_div_iff hp).mpr (by grind)
    unfold Close at *;grind
  | inr hc =>
    have hp : 0 < 1-c := by grind
    obtain ⟨N,hN⟩ := hf (ε/(1-c)) ((Rat.lt_div_iff hp).mpr (by grind))
    refine ⟨N,fun n hn => ?_⟩
    have h := (hN n hn).scale (show 0 ≤ -c by grind)
    have hg := Rat.div_mul_cancel (a := ε) (Rat.ne_of_gt hp)
    have hb : 0 < ε/(1-c) := (Rat.lt_div_iff hp).mpr (by grind)
    unfold Close at *;grind

theorem approximations {μ ν : Nat → Law} (h : Matched μ ν) (t k : Nat) :
    Together (fun n => (μ n).approximation t k) (fun n => (ν n).approximation t k) := by
  induction t with
  | zero =>
    simp only [Law.approximation_zero]
    exact fun _ he => ⟨0,fun _ _ => by unfold Close; grind⟩
  | succ t ih =>
    simp only [Law.approximation_step]
    exact ih.add ((h t).mul (basis t k))


/-- Lemma 5.1 with the exponent rounded toward zero in the
positive power used to clear the inequality. -/
def Growth (μ : Nat → Law) :=
  ∃ (K : Rat) (D : Nat), 0 < K ∧
    ∀ n t, (μ n).M t * (2:Rat)^(3*t*t/4) ≤ K * (2:Rat)^(D*(t+1))

def Small (μ : Nat → Law) :=
  ∀ ε : Rat, 0 < ε → ∃ T : Nat, ∀ t, T ≤ t → ∀ n, (μ n).M t * majorant t ≤ ε

theorem power_mono {i j : Nat} (h : i ≤ j) : (2:Rat)^i ≤ 2^j := by
  have he := Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (show 0 < 2 by decide) h)
  rw [Rat.natCast_pow,Rat.natCast_pow,Rat.natCast_ofNat] at he
  exact he

theorem room {D t : Nat} (ht : 8*D+8 ≤ t) :
    Bounds.tri t + t + D*(t+1) ≤ 3*t*t/4 := by
  have h := Nat.mul_le_mul_right t ht
  have h1 : D ≤ D*t := by
    have hh := Nat.mul_le_mul_left D (show 1 ≤ t by omega)
    simpa only [Nat.mul_one] using hh
  unfold Bounds.tri
  rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_assoc 3]
  rw [Nat.add_mul,Nat.mul_assoc 8] at h
  omega

theorem decays {μ : Nat → Law} (h : Growth μ) : Small μ := by
  obtain ⟨K,D,hK,hu⟩ := h
  intro ε he
  obtain ⟨L,hL⟩ := q_small (ε/K) ((Rat.lt_div_iff hK).mpr (by grind))
  refine ⟨L+8*D+8,fun t ht n => ?_⟩
  have h1 := (Rat.lt_div_iff hK).mp (hL t (by omega))
  have h2 := power_mono (room (t := t) (D := D) (by omega))
  have h3 := Rat.mul_le_mul_of_nonneg_left h2 ((μ n).M_nn t)
  have h4 := Rat.le_trans h3 (hu n t)
  rw [Lean.Grind.Semiring.pow_add,Lean.Grind.Semiring.pow_add,Rat.mul_assoc,
    ← Rat.mul_assoc ((μ n).M t), ← Rat.mul_assoc] at h4
  have hp {a : Nat} : 0 < (2:Rat)^a := Rat.pow_pos (by decide +kernel)
  have h5 := Rat.le_of_mul_le_mul_right h4 hp
  have h6 := q_clear t
  rw [Rat.natCast_pow,Rat.natCast_ofNat] at h6
  have h7 := Rat.mul_le_mul_of_nonneg_right h5 (q_nn t)
  rw [Rat.mul_assoc, h6, Rat.mul_one] at h7
  have h8 := Rat.mul_nonneg (q_nn t) (Rat.le_of_lt hK)
  unfold majorant
  grind

/-- Quantitative coefficient inversion. No interchange of infinite sums. -/
theorem coefficients {μ ν : Nat → Law} (hm : Matched μ ν) (ha : Small μ) (hb : Small ν)
    (k : Nat) : Together (fun n => (μ n).prob k) (fun n => (ν n).prob k) := by
  intro ε he
  have hx : 0 < ε/3 := by grind
  obtain ⟨A,hA⟩ := ha _ hx
  obtain ⟨B,hB⟩ := hb _ hx
  let t := A+B
  obtain ⟨N,hN⟩ := approximations hm t k _ hx
  refine ⟨N,fun n hn => ?_⟩
  have h1 := ((μ n).expected_error t k).enlarge (hA t (by unfold t;omega) n)
  have h2 := ((ν n).expected_error t k).enlarge (hB t (by unfold t;omega) n)
  exact ((h1.trans (hN n hn)).trans h2.symm).enlarge (by grind)

theorem probabilities {μ ν : Nat → Law} (hm : Matched μ ν) (ha : Growth μ) (hb : Growth ν)
    (k : Nat) : Together (fun n => (μ n).prob k) (fun n => (ν n).prob k) :=
  coefficients hm (decays ha) (decays hb) k

/-- A real limit represented by its open rational lower cut. -/
def cut (v : Nat → Rat) (x : Rat) :=
  ∃ ε : Rat, 0 < ε ∧ ∃ N : Nat, ∀ n, N ≤ n → x+ε < v n

theorem Together.cut_eq {f g : Nat → Rat} (h : Together f g) : cut f = cut g := by
  have one {a b : Nat → Rat} (h : Together a b) (x : Rat) (hx : cut a x) : cut b x := by
    obtain ⟨ε,he,N,hN⟩ := hx
    obtain ⟨M,hM⟩ := h (ε/2) (by grind)
    refine ⟨ε/2,by grind,N+M,fun n hn => ?_⟩
    have := hN n (by omega)
    have := (hM n (by omega)).1
    grind
  have hg : Together g f := by
    intro ε he
    obtain ⟨N,hN⟩ := h ε he
    exact ⟨N, fun n hn => (hN n hn).symm⟩
  exact funext fun x => propext ⟨one h x,one hg x⟩

theorem law_eq {μ ν : Nat → Law} (hm : Matched μ ν) (ha : Growth μ) (hb : Growth ν) :
    (fun k => cut (fun n => (μ n).prob k)) = fun k => cut (fun n => (ν n).prob k) :=
  funext fun k => (probabilities hm ha hb k).cut_eq


/-- Cauchy condition for the finite approximants of a moment. -/
def Regular (f : Nat → Rat) :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ i j, N ≤ i → N ≤ j → Close (f i) (f j) ε

theorem same_moment {f h : Nat → Rat} (hf : Regular f) (hh : Regular h)
    (hc : cut f = cut h) : Together f h := by
  have side {u v : Nat → Rat} {n : Nat} {ε : Rat} (he : 0 < ε)
      (hu : ∀ i, n ≤ i → Close (u i) (u n) (ε/4))
      (hv : ∀ i, n ≤ i → Close (v i) (v n) (ε/4))
      (hc : cut u = cut v) : u n ≤ v n + ε := by
    have hx : cut u (u n - ε/2) := by
      refine ⟨ε/8,by grind,n,fun i hi => ?_⟩
      have := (hu i hi).2
      grind
    rw [hc] at hx
    obtain ⟨δ,hd,N,hN⟩ := hx
    have h1 := (hv (N+n) (by omega)).1
    have h2 := hN (N+n) (by omega)
    grind
  intro ε he
  obtain ⟨N,hN⟩ := hf (ε/4) (by grind)
  obtain ⟨M,hM⟩ := hh (ε/4) (by grind)
  refine ⟨N+M,fun n hn => ?_⟩
  have h1 (i : Nat) (hi : n ≤ i) := hN i n (by omega) (by omega)
  have h2 (i : Nat) (hi : n ≤ i) := hM i n (by omega) (by omega)
  exact ⟨side he h1 h2 hc, side he h2 h1 hc.symm⟩

theorem regular_points {μ : Nat → Law} (hg : Growth μ) (hr : ∀ t, Regular (fun n => (μ n).M t))
    (k : Nat) : Regular (fun n => (μ n).prob k) := by
  have step (t : Nat) : Regular (fun n => (μ n).approximation t k) := by
    induction t with
    | zero =>
      simp only [Law.approximation_zero]
      exact fun _ he => ⟨0,fun _ _ _ _ => by unfold Close;grind⟩
    | succ t ih =>
      intro ε he
      obtain ⟨N,hN⟩ := ih (ε/2) (by grind)
      let A := majorant t
      have ha : 0 < A := Rat.pow_pos (by decide +kernel)
      obtain ⟨M,hM⟩ := hr t (ε/2/A) ((Rat.lt_div_iff ha).mpr (by grind))
      refine ⟨N+M,fun i j hi hj => ?_⟩
      have ho := hN i j (by omega) (by omega)
      have hh := hM i j (by omega) (by omega)
      have hb : Close (basis t k) 0 A := abs_basis t k
      dsimp only at ho hh ⊢
      rw [Law.approximation_step,Law.approximation_step]
      have hd := Rat.div_mul_cancel (a := ε/2) (Rat.ne_of_gt ha)
      have hx := Rat.mul_le_mul_of_nonneg_right hb.1
        (show 0 ≤ ε/2/A from Rat.le_of_lt ((Rat.lt_div_iff ha).mpr (by grind)))
      have hy := Rat.mul_le_mul_of_nonneg_right hb.2
        (show 0 ≤ ε/2/A from Rat.le_of_lt ((Rat.lt_div_iff ha).mpr (by grind)))
      unfold Close at *
      cases (Rat.le_total : 0 ≤ basis t k ∨ basis t k ≤ 0) with
      | inl h =>
        have h1 := Rat.mul_le_mul_of_nonneg_right hh.1 h
        have h2 := Rat.mul_le_mul_of_nonneg_right hh.2 h
        grind
      | inr h =>
        have h1 := Rat.mul_le_mul_of_nonneg_right hh.1 (show 0 ≤ -basis t k by grind)
        have h2 := Rat.mul_le_mul_of_nonneg_right hh.2 (show 0 ≤ -basis t k by grind)
        grind
  intro ε he
  obtain ⟨T,hT⟩ := decays hg (ε/3) (by grind)
  obtain ⟨N,hN⟩ := step T (ε/3) (by grind)
  refine ⟨N,fun i j hi hj => ?_⟩
  have h1 := ((μ i).expected_error T k).enlarge (hT T (Nat.le_refl _) i)
  have h2 := ((μ j).expected_error T k).enlarge (hT T (Nat.le_refl _) j)
  exact ((h1.trans (hN i j hi hj)).trans h2.symm).enlarge (by grind)

/-- Moment determinacy including existence and equality of every
coordinate limit. No Cauchy hypothesis on the coordinates is required. -/
theorem uniqueness {μ ν : Nat → Law} (ha : Growth μ) (hb : Growth ν)
    (ma : ∀ t, Regular (fun n => (μ n).M t))
    (mb : ∀ t, Regular (fun n => (ν n).M t))
    (equal : ∀ t, cut (fun n => (μ n).M t) = cut (fun n => (ν n).M t)) :
    ∀ k, Regular (fun n => (μ n).prob k) ∧ Regular (fun n => (ν n).prob k) ∧
      cut (fun n => (μ n).prob k) = cut (fun n => (ν n).prob k) := by
  have hm : Matched μ ν := fun t => same_moment (ma t) (mb t) (equal t)
  exact fun k => ⟨regular_points ha ma k,regular_points hb mb k,(probabilities hm ha hb k).cut_eq⟩

end Dicyclic.MomentLaw

end
section -- IntersectionLimit

/-!
The Gaussian intersection law at fixed dimension excess. This module
works directly with the rational quotient of the binary incidence counts.
All estimates are uniform over tests with values in [0,1], including
the powers q^(th) in the Gaussian moment formula.
-/
namespace Dicyclic.IntersectionLimit

set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.Variation Dicyclic.GaussianProducts Dicyclic.MomentLaw

def H (x : Int) (j : Nat) := j + x.toNat

def K (x : Int) (j : Nat) := j + (-x).toNat

theorem weight (x : Int) (j : Nat) :
    piTerm x.natAbs j = q (H x j * K x j) * (recip (H x j) * recip (K x j)) := by
  by_cases hx : 0 ≤ x
  · have hh : H x j = j+x.natAbs := by unfold H;omega
    have hk : K x j = j := by unfold K;omega
    rw [hh,hk,Nat.mul_comm,Rat.mul_comm (recip _),piTerm]
  · rw [show H x j = j by unfold H;omega, show K x j = j+x.natAbs by unfold K;omega]
    rfl

/-- Ambient dimension, dimensions of the two subspaces, dimension
excess and a common lower bound on all dimensions and codimensions. -/
structure Range (n a b : Nat) (x : Int) (N : Nat) : Prop where
  ar : a ≤ n
  br : b ≤ n
  excess : (a:Int) + b - n = x
  lowA : N ≤ a
  lowB : N ≤ b
  coA : N ≤ n-a
  coB : N ≤ n-b

variable {n a b j L N : Nat} {x : Int}

theorem Range.indices (d : Range n a b x N) (j : Nat) :
    N-j ≤ a-H x j ∧ N-j ≤ b-H x j ∧
    (j ≤ N → H x j ≤ a ∧ H x j ≤ b) := by
  rcases d with ⟨_,_,_,_,_,_,_⟩
  unfold H
  omega

theorem Range.inter (d : Range n a b x N) (_ha : H x j ≤ a) (hb : H x j ≤ b) :
    b-H x j ≤ n-a ∧ n-a-(b-H x j) = K x j := by
  rcases d with ⟨_,_,_,_,_,_,_⟩
  unfold H K at *
  omega

theorem Range.norm (d : Range n a b x N) (ha : H x j ≤ a) (hb : H x j ≤ b) :
    chance n a b (H x j) = piTerm x.natAbs j * interFactor n a b (H x j) := by
  rw [intersection ha hb d.ar (d.inter ha hb).1,(d.inter ha hb).2,weight]


variable {n a b j L N : Nat} {x : Int}

def bias (n a b : Nat) (x : Int) (j : Nat) : Rat :=
  if H x j ≤ a ∧ H x j ≤ b then interFactor n a b (H x j) else 0

theorem Range.bias_close (d : Range n a b x N) (hL : N ≤ L) (j : Nat) :
    Close (bias n a b x j) (P L) (340 * q (N-j)) := by
  unfold bias
  split
  next =>
    have ha := d.indices j
    have hn : N ≤ n := Nat.le_trans d.lowA d.ar
    have e := joint_close (q_mono (Nat.le_trans (Nat.sub_le N j) d.lowA)) (q_mono ha.1)
      (q_mono (Nat.le_trans (Nat.sub_le N j) d.lowB)) (q_mono ha.2.1)
      (q_mono (Nat.le_trans (Nat.sub_le N j) d.coA))
      (q_mono (Nat.le_trans (Nat.sub_le N j) hn))
      (q_mono (Nat.le_trans (Nat.sub_le N j) d.coB))
      (q_mono (Nat.le_trans (Nat.sub_le N j) hL))
    have h := e.scale (P_unit L).1
    have he : P L * (ratio a (a-H x j) * (ratio b (b-H x j) *
         (ratio (n-a) n * ratio (n-b) L))) = interFactor n a b (H x j) := by
      conv => rhs; rw [← Rat.mul_one (interFactor _ _ _ _),← P_cancel L]
      unfold ratio interFactor
      grind
    rw [he,Rat.mul_one] at h
    apply h.enlarge
    have := Rat.mul_le_mul_of_nonneg_right (P_unit L).2 (q_nn (N-j))
    grind
  next h =>
    rw [show N-j=0 by have := d.indices j;omega,q_zero]
    have := P_unit L
    unfold Close
    grind

theorem pi_shift_bound (d j N : Nat) :
    piTerm d j * q (N-j) ≤ 32*q N*q j := by
  have h1 := q_mono (Nat.mul_le_mul_left j (Nat.le_add_right j d))
  have h2 : q (j*j) ≤ 2*(q j*q j) := square_geom _
  have h3 : q j * q (N-j) ≤ q N := by rw [← q_add];exact q_mono (by omega)
  have h4 : piTerm d j ≤ 32*(q j*q j) := by have := pi_le d j;grind
  have h5 := Rat.mul_le_mul_of_nonneg_right h4 (q_nn (N-j))
  have h6 := Rat.mul_le_mul_of_nonneg_right h3 (q_nn j)
  grind

def term (n a b : Nat) (x : Int) (j : Nat) : Rat :=
  if H x j ≤ a ∧ H x j ≤ b then chance n a b (H x j) else 0

theorem Range.term_eq (d : Range n a b x N) (j : Nat) :
    term n a b x j = piTerm x.natAbs j * bias n a b x j := by
  unfold term bias
  split
  next h => exact d.norm h.1 h.2
  next => rw [Rat.mul_zero]

theorem Range.term_close (d : Range n a b x N) (hL : N ≤ L) (j : Nat) :
    Close (term n a b x j) (P L * piTerm x.natAbs j) (10880*q N*q j) := by
  rw [d.term_eq,Rat.mul_comm (P L)]
  apply ((d.bias_close hL j).scale (pi_nn _ _)).enlarge
  have := pi_shift_bound x.natAbs j N
  grind


variable {n a b j L N : Nat} {x : Int} {f : Nat → Rat}

def UnitTest (f : Nat → Rat) := ∀ h, 0 ≤ f h ∧ f h ≤ 1

def finite (n a b : Nat) (x : Int) (f : Nat → Rat) :=
  sum (unsigned n) (fun j => term n a b x j * f (H x j))

def limitSum (x : Int) (f : Nat → Rat) (L : Nat) :=
  P L * sum (unsigned L) (fun j => piTerm x.natAbs j * f (H x j))

theorem Range.test_close (d : Range n a b x N) (hL : N ≤ L) (hf : UnitTest f) (j : Nat) :
    Close (term n a b x j * f (H x j)) (P L * (piTerm x.natAbs j * f (H x j)))
      (10880*q N*q j) := by
  rw [← Rat.mul_assoc,Rat.mul_comm _ (f _),Rat.mul_comm (_ * _) (f _)]
  apply ((d.term_close hL j).scale (hf _).1).enlarge
  have h := Rat.mul_le_mul_of_nonneg_right (hf (H x j)).2
      (Rat.mul_nonneg (q_nn N) (q_nn j))
  grind

theorem Range.stable (d : Range n a b x N) (hL : n ≤ L) (f : Nat → Rat) :
    sum (unsigned L) (fun j => term n a b x j * f (H x j)) = finite n a b x f := by
  induction hL with
  | refl => rfl
  | @step L h ih =>
    rw [unsigned,sum,ih]
    have hx : ¬(H x (L+1) ≤ a ∧ H x (L+1) ≤ b) := by
      have := d.ar
      have he : n ≤ L := h
      unfold H
      omega
    rw [term,ite_eq_right hx,Rat.zero_mul,Rat.zero_add]

theorem summed {u v e : Nat → Rat} (h : ∀ j, Close (u j) (v j) (e j)) (L : Nat) :
    Close (sum (unsigned L) u) (sum (unsigned L) v) (sum (unsigned L) e) := by
  constructor
  · rw [← sum_add]
    exact sum_mono _ fun j _ => (h j).1
  · rw [← sum_add]
    exact sum_mono _ fun j _ => (h j).2

/-- Uniform variation bound for the intersection of an a-space with a
uniform b-space in dimension n. The test may vary with all dimensions. -/
theorem Range.variation (d : Range n a b x N) (hL : n ≤ L) (hf : UnitTest f) :
    Close (finite n a b x f) (limitSum x f L) (21760*q N) := by
  have he := summed
    (u := fun j => term n a b x j * f (H x j))
    (v := fun j => P L * (piTerm x.natAbs j * f (H x j)))
    (e := fun j => 10880*q N*q j)
    (d.test_close (Nat.le_trans d.lowA (Nat.le_trans d.ar hL)) hf) L
  rw [d.stable hL,sum_left,sum_left] at he
  apply he.enlarge
  have hb : sum (unsigned L) q ≤ 2 := by have := Gu L;have := q_nn L;grind
  have := Rat.mul_le_mul_of_nonneg_left hb (q_nn N)
  grind


variable {n a b j L N : Nat} {x : Int} {f : Nat → Rat}

/-- Probability for a given intersection dimension, with impossible
dimensions set to zero before forming the quotient. -/
def atom (n a b h : Nat) : Rat :=
  if h ≤ a ∧ h ≤ b ∧ b-h ≤ n-a then chance n a b h else 0

def expect (n a b : Nat) (f : Nat → Rat) :=
  sum (unsigned n) (fun h => atom n a b h * f h)

theorem Range.atom_eq (d : Range n a b x N) (j : Nat) :
    atom n a b (H x j) = term n a b x j := by
  unfold atom term
  by_cases h : H x j ≤ a ∧ H x j ≤ b
  · rw [ite_eq_left ⟨h.1,h.2,(d.inter h.1 h.2).1⟩,ite_eq_left h]
  rw [ite_eq_right (fun p => h ⟨p.1,p.2.1⟩),ite_eq_right h]

private theorem reindex (g : Nat → Rat) (n s : Nat) (lo : ∀ h, h < s → g h = 0)
    (hi : ∀ h, n < h → g h = 0) :
    sum (unsigned n) g = sum (unsigned n) (fun j => g (j+s)) := by
  have hb : sum (unsigned s) g = g s := by
    induction s with
    | zero => rw [unsigned,sum,sum,Rat.add_zero]
    | succ s ih =>
      rw [unsigned,sum,ih (fun h hh => lo h (by omega)),lo s (by omega),Rat.add_zero]
  have he (k : Nat) : sum (unsigned (k+s)) g = sum (unsigned k) (fun j => g (j+s)) := by
    induction k with
    | zero => rw [Nat.zero_add,hb,unsigned,sum,sum,Rat.add_zero,Nat.zero_add]
    | succ k ih =>
      rw [show k+1+s=k+s+1 by omega,unsigned,sum,ih,unsigned,sum,show k+1+s=k+s+1 by omega]
  have hu (k : Nat) : sum (unsigned (n+k)) g = sum (unsigned n) g := by
    induction k with
    | zero => rfl
    | succ k ih => rw [← Nat.add_assoc,unsigned,sum,hi (n+k+1) (by omega),ih,Rat.zero_add]
  rw [← he,hu]

theorem Range.exact (d : Range n a b x N) (f : Nat → Rat) :
    expect n a b f = finite n a b x f := by
  have e (j : Nat) : term n a b x j * f (H x j) =
      atom n a b (j+x.toNat) * f (j+x.toNat) := by rw [← d.atom_eq];rfl
  simp only [expect,finite,e]
  apply reindex
  · intro h hh
    have hp : ¬(h ≤ a ∧ h ≤ b ∧ b-h ≤ n-a) := by
      have := d.excess;have := d.ar;omega
    rw [atom,ite_eq_right hp,Rat.zero_mul]
  · intro h hh
    rw [atom,ite_eq_right (by have := d.ar;omega),Rat.zero_mul]

theorem Range.estimate (d : Range n a b x N) (hL : n ≤ L) (hf : UnitTest f) :
    Close (expect n a b f) (limitSum x f L) (21760*q N) := by
  rw [d.exact]
  exact d.variation hL hf


variable {n a b j L N M : Nat} {x : Int} {f : Nat → Rat}

theorem canonical (x : Int) (N : Nat) :
    Range (2*N+x.natAbs) (N+x.toNat) (N+x.toNat) x N := by
  constructor <;> omega

theorem uniform_truncation (hf : UnitTest f) (hL : 2*N+x.natAbs ≤ L)
    (hM : 2*N+x.natAbs ≤ M) : Close (limitSum x f L) (limitSum x f M) (43520*q N) := by
  apply (((canonical x N).estimate hL hf).symm.trans ((canonical x N).estimate hM hf)).enlarge
  grind

theorem Range.uniform (d : Range n a b x N) (hf : UnitTest f)
    (hL : 2*N+x.natAbs ≤ L) : Close (expect n a b f) (limitSum x f L) (65280*q N) := by
  apply ((d.estimate (Nat.le_add_right n L) hf).trans
    (uniform_truncation hf (M := L) (by omega) hL)).enlarge
  grind

theorem regular (x : Int) (hf : UnitTest f) : Regular (limitSum x f) := by
  intro ε he
  obtain ⟨N,hN⟩ := q_small (ε/2048) (by grind)
  have hn := hN N (Nat.le_refl _)
  have := q_nn N
  exact ⟨2*N+x.natAbs,fun _ _ hi hj => (uniform_truncation hf hi hj).enlarge (by grind)⟩

/-- Both dimensions and both codimensions tend to infinity at fixed
excess. Finitely many initial terms may be arbitrary. -/
def Expanding (n a b : Nat → Nat) (x : Int) :=
  ∀ N, ∃ I, ∀ i, I ≤ i → Range (n i) (a i) (b i) x N

variable {r A B : Nat → Nat}

theorem Expanding.match_limit (d : Expanding r A B x) (hf : UnitTest f) :
    Together (fun i => expect (r i) (A i) (B i) f) (limitSum x f) := by
  intro ε he
  obtain ⟨N,hN⟩ := q_small (ε/2048) (by grind)
  obtain ⟨I,hI⟩ := d N
  have hn := hN N (Nat.le_refl _)
  have := q_nn N
  exact ⟨I+2*N+x.natAbs,fun i hi => ((hI i (by omega)).uniform hf (by omega)).enlarge (by grind)⟩

theorem Expanding.regular (d : Expanding r A B x) (hf : UnitTest f) :
    Regular (fun i => expect (r i) (A i) (B i) f) := by
  intro ε he
  obtain ⟨N,hN⟩ := q_small (ε/2048) (by grind)
  obtain ⟨I,hI⟩ := d N
  refine ⟨I,fun i j hi hj => ?_⟩
  let L := r i + r j
  have h1 := (hI i hi).estimate (Nat.le_add_right _ (r j)) hf
  have h2 := (hI j hj).estimate (Nat.le_add_left _ (r i)) hf
  apply (h1.trans h2.symm).enlarge
  have hn := hN N (Nat.le_refl _)
  have := q_nn N
  grind


variable {n a b L N : Nat} {x : Int} {f : Nat → Rat} {r A B : Nat → Nat}

theorem bounds (x : Int) (hf : UnitTest f) (L : Nat) :
    0 ≤ limitSum x f L ∧ limitSum x f L ≤ 1 + 32*q L := by
  constructor
  · exact Rat.mul_nonneg (P_unit L).1 (sum_nonneg _ fun j _ =>
      Rat.mul_nonneg (pi_nn _ _) (hf _).1)
  · apply Rat.le_trans _ (pi_normalized x.natAbs L).1
    apply Rat.mul_le_mul_of_nonneg_left _ (P_unit L).1
    apply sum_mono
    intro j _
    have h := Rat.mul_le_mul_of_nonneg_left (hf (H x j)).2 (pi_nn x.natAbs j)
    rwa [Rat.mul_one] at h

def powerTest (t h : Nat) : Rat := q (t*h)

theorem power_test (t : Nat) : UnitTest (powerTest t) :=
  fun _ => ⟨q_nn _,q_one _⟩

def R (x : Int) (t : Nat) := limitSum x (powerTest t)
def Rcut (x : Int) (t : Nat) := cut (R x t)

theorem formula (x : Int) (t L : Nat) :
    R x t L = P L * sum (unsigned L) (fun j =>
      q (H x j*K x j) * (recip (H x j) * recip (K x j)) * q (t*H x j)) := by
  simp only [R,limitSum,weight,powerTest]

theorem R_bounds (x : Int) (t : Nat) (y : Rat) :
    (y < 0 → Rcut x t y) ∧ (Rcut x t y → y < 1) := by
  constructor
  · intro hy
    refine ⟨-y/2,by grind,0,fun i _ => ?_⟩
    have h : 0 ≤ R x t i := (bounds x (power_test t) i).1
    grind
  · rintro ⟨ε,he,N,hN⟩
    obtain ⟨L,hL⟩ := q_small ε he
    have h := hN (L+N) (by omega)
    have h1 := hL (L+N) (by omega)
    have h2 : R x t (L+N) ≤ 1+32*q (L+N) := (bounds x (power_test t) _).2
    grind

theorem R_zero (x : Int) (y : Rat) : Rcut x 0 y ↔ y < 1 := by
  refine ⟨(R_bounds x 0 y).2,fun hy => ?_⟩
  obtain ⟨N,hN⟩ := q_small ((1-y)/2) (by grind)
  refine ⟨(1-y)/2,by grind,N,fun n hn => ?_⟩
  have h := hN n hn
  have h1 := (pi_normalized x.natAbs n).2
  simp only [R,limitSum,powerTest,Nat.zero_mul,q_zero,Rat.mul_one]
  unfold piSum at h1
  grind

theorem R_regular (x : Int) (t : Nat) : Regular (R x t) := regular x (power_test t)

/-- The finite Gaussian intersection average converges to the weighted
law R_t of §5 for every t, with the same quantitative estimate. -/
theorem Expanding.R_limit (d : Expanding r A B x) (t : Nat) :
    Regular (fun i => expect (r i) (A i) (B i) (powerTest t)) ∧
      cut (fun i => expect (r i) (A i) (B i) (powerTest t)) = Rcut x t :=
  ⟨d.regular (power_test _),(d.match_limit (power_test _)).cut_eq⟩

theorem Range.R_estimate (d : Range n a b x N) (hL : n ≤ L) (t : Nat) :
    Close (expect n a b (powerTest t)) (R x t L) (21760*q N) :=
  d.estimate hL (power_test _)


/-- After projection to S/D', j is the common dimension in E₀ and
d' = dim D'. The excess loses j and is independent of d'. -/
theorem projected_range {r t b b' j d' N : Nat} {x : Int}
    (hj : j ≤ d')
    (hx : (b:Int) + b' - r = x)
    (h1 : N+d' ≤ b) (h2 : N+d' ≤ b')
    (h3 : N+t+d'+b ≤ r) (h4 : N+t+b' ≤ r) :
    Range (r-t-d') (b-j) (b'-d') (x+t-j) N := by
  constructor <;> omega

def shifted (t j h : Nat) : Rat := q (t*(j+h))

theorem shift (n a b j t : Nat) :
    expect n a b (shifted t j) = q (t*j) * expect n a b (powerTest t) := by
  unfold expect
  rw [← sum_left]
  have he (h : Nat) : atom n a b h * shifted t j h =
      q (t*j) * (atom n a b h * powerTest t h) := by
    rw [shifted,Nat.mul_add,q_add,powerTest]
    grind
  simp only [he]

theorem Range.shifted_estimate {n a b N L : Nat} {x : Int}
    (d : Range n a b x N) (hL : n ≤ L) (j t : Nat) :
    Close (expect n a b (shifted t j)) (q (t*j) * R x t L) (21760*q N) := by
  rw [shift]
  apply ((d.R_estimate hL t).scale (q_nn _)).enlarge
  have := Rat.mul_le_mul_of_nonneg_right (q_one (t*j)) (q_nn N)
  grind

theorem projected_estimate {r t b b' j d' N L : Nat} {x : Int}
    (hj : j ≤ d') (hx : (b:Int) + b' - r = x)
    (h1 : N+d' ≤ b) (h2 : N+d' ≤ b')
    (h3 : N+t+d'+b ≤ r) (h4 : N+t+b' ≤ r) (hL : r-t-d' ≤ L) :
    Close (expect (r-t-d') (b-j) (b'-d') (shifted t j))
      (q (t*j) * R (x+t-j) t L) (21760*q N) :=
  (projected_range hj
    hx h1 h2 h3 h4).shifted_estimate hL j t


end Dicyclic.IntersectionLimit

end
section -- MomentWeights

/-!
Rational weights for the positive series of §5. On the parity lattice
the two doubled exponents have even sum. This keeps every operation
rational, including the terms for half-integer offsets.
-/
namespace Dicyclic.MomentWeights

set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.MomentLaw

def Q (z : Int) : Rat := q z.toNat / q (-z).toNat

@[simp] theorem Q_zero : Q 0 = 1 := by decide +kernel

theorem Q_pos (i : Int) : 0 < Q i := by
  apply (Rat.lt_div_iff (q_pos _)).mpr
  rw [Rat.zero_mul];exact q_pos _

theorem Q_nn (i : Int) : 0 ≤ Q i := Rat.le_of_lt (Q_pos _)

@[simp] theorem Q_nat (n : Nat) : Q n = q n := by
  unfold Q
  rw [Int.toNat_natCast,show (-(n:Int)).toNat = 0 by omega,q_zero]
  grind

theorem Q_clear (i : Int) : Q i * q (-i).toNat = q i.toNat :=
  Rat.div_mul_cancel (Rat.ne_of_gt (q_pos _))

theorem Q_add (i j : Int) : Q (i+j) = Q i * Q j := by
  have he : (i+j).toNat + ((-i).toNat+(-j).toNat) =
      i.toNat+j.toNat+(-(i+j)).toNat := by omega
  have e := congrArg q he
  rw [q_add _ ((-i).toNat+(-j).toNat), q_add (-i).toNat,q_add _ (-(i+j)).toNat,q_add i.toNat] at e
  have h := Q_clear i
  have g := Q_clear j
  have k := Q_clear (i+j)
  have hp := Rat.mul_pos (q_pos (-(i+j)).toNat)
    (Rat.mul_pos (q_pos (-i).toNat) (q_pos (-j).toNat))
  rw [← k,← h,← g] at e
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ hp <;> grind

theorem Q_sub (i j : Int) : Q (i-j) = Q i / Q j := by
  have h : Q (i-j) * Q j = Q i := by rw [← Q_add,Int.sub_add_cancel]
  rw [← h]
  have := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Q_pos j))
  rw [Rat.div_def,Rat.mul_assoc,this,Rat.mul_one]

theorem Q_neg (i : Int) : Q (-i) = (Q i)⁻¹ := by
  rw [← Int.zero_sub,Q_sub,Q_zero,Rat.div_def,Rat.one_mul]

theorem Q_pow (n : Nat) : Q (-(n:Int)) = (2:Rat)^n := by
  have h := q_clear n
  rw [Rat.natCast_pow,Rat.natCast_ofNat] at h
  have hp := Rat.inv_mul_cancel _ (Rat.ne_of_gt (q_pos n))
  rw [Q_neg,Q_nat]
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ (q_pos n) <;> grind

theorem Q_mono {i j : Int} (h : i ≤ j) : Q j ≤ Q i := by
  have h1 : j = i+((j-i).toNat:Int) := by omega
  rw [h1,Q_add,Q_nat]
  have h2 := Rat.mul_le_mul_of_nonneg_left (q_one (j-i).toNat) (Q_nn i)
  rwa [Rat.mul_one] at h2


/-- Twice the exponent of w_m(u,u+a) q^(t(u+a)), where x=2u+t. -/
def D (m t : Nat) (x : Int) (a : Nat) : Int :=
  x*x + (2-(m:Int)-t)*x + ((m:Int)-2)*t +
    2*((a:Int)*a+(x+1-m)*a)

abbrev Entry := Int → Nat → Int → Nat → Rat

def pair (m t : Nat) (x : Int) (a : Nat) (y : Int) (b : Nat) : Rat :=
  Q ((D m t x a + D m t y b)/2) * (recip a * recip b)

def Parity (s t : Nat) (x y : Int) := (x-(t:Int)) % 2 = s ∧ (y-(t:Int)) % 2 = s
instance (s t : Nat) (x y : Int) : Decidable (Parity s t x y) := by unfold Parity; infer_instance

def cube (L : Nat) (f : Entry) :=
  sum (signed L) fun x => sum (unsigned L) fun a =>
    sum (signed L) fun y => sum (unsigned L) fun b => f x a y b

def restricted (s t : Nat) (f : Entry) : Entry :=
  fun x a y b => if Parity s t x y then f x a y b else 0

theorem pair_pos (m t : Nat) (x : Int) (a : Nat) (y : Int) (b : Nat) :
    0 < pair m t x a y b :=
  Rat.mul_pos (Q_pos _) (Rat.mul_pos (recip_pos _) (recip_pos _))

theorem pair_nn (m t : Nat) (x : Int) (a : Nat) (y : Int) (b : Nat) :
    0 ≤ pair m t x a y b := Rat.le_of_lt (pair_pos _ _ _ _ _ _)

theorem parity_even {s t : Nat} {x y : Int} (h : Parity s t x y) :
    (x+y)%2 = 0 := by unfold Parity at h; omega

theorem exponent_exact {s t : Nat} {x y : Int} (h : Parity s t x y)
    (m a b : Nat) : 2*((D m t x a + D m t y b)/2) = D m t x a + D m t y b := by
  let z := (x+y)/2
  have hy : y = 2*z-x := by have := parity_even h;unfold z;omega
  have ex : ∃ k, D m t x a + D m t y b = 2*k := by
    refine ⟨x*x + 2*z*z - 2*x*z + (2-(m:Int)-t)*z + ((m:Int)-2)*t +
      (a:Int)*a + (x+1-m)*a + (b:Int)*b + (y+1-m)*b,?_⟩
    unfold D
    rw [hy];grind
  obtain ⟨k,hk⟩ := ex
  omega


end Dicyclic.MomentWeights

end
section -- FlagScale

/-! Convert the centered weights of §4 to the actual pair counts. -/
namespace Dicyclic.FlagScale

set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.Variation Dicyclic.GaussianProducts Dicyclic.MomentWeights

def flagCount (n m b c : Nat) : Nat :=
  Flags.gauss n (c-m) * Flags.gauss c b * 2^(b*(n+m-c)+2*(n+m)-b-c)

def base (p : Params) (n : Nat) : Int :=
  let u : Int := (r p n / 2 : Nat)
  let v := u + p.d
  (u+1)*((r p n:Int)-u) + (v-m p+1)*((r p n:Int)-v)

def scale (p : Params) (n : Nat) : Rat := Q (-(base p n + base p n)) * recip n

theorem scale_pos (p : Params) (n : Nat) : 0 < scale p n :=
  Rat.mul_pos (Q_pos _) (recip_pos _)

def w (n m b c : Nat) := (c-m)*(n-(c-m)) + b*(c-b) + (b*(n+m-c)+2*(n+m)-b-c)

theorem weight {n m b c : Nat} (ha : m ≤ c) (hc : c ≤ n+m) (hb : b ≤ c) :
    (w n m b c : Int) = ((c:Int)-m+1)*((n:Int)+m-c) + ((b:Int)+1)*((n:Int)+m-b) := by
  unfold w
  have hg : c-m ≤ n := by omega
  have h : b ≤ b*(n+m-c)+2*(n+m) := by omega
  have hu : c ≤ b*(n+m-c)+2*(n+m)-b := by omega
  rw [Int.natCast_add,Int.natCast_add,Int.natCast_mul,Int.natCast_mul,
    Int.natCast_sub hg,Int.natCast_sub ha,Int.natCast_sub hb,Int.natCast_sub hu,
    Int.natCast_sub h,Int.natCast_add,Int.natCast_mul,Int.natCast_mul,
    Int.natCast_sub hc,Int.natCast_add]
  grind

theorem shifted (p : Params) (n : Nat) (i j : Int) (hp : r p n % 2 = p.s)
    (hb : 0 ≤ B p n i) (hg : (m p:Int) ≤ C p n j) (hc : C p n j ≤ r p n) (hi : p.ok i j) :
    (w n (m p) (B p n i).toNat (C p n j).toNat : Int) =
      base p n - i*(i+p.A) - j*(j+p.C) := by
  have hbc : B p n i ≤ C p n j := by unfold Params.ok at hi;unfold B C;omega
  have h1 : m p ≤ (C p n j).toNat := by omega
  have h2 : (C p n j).toNat ≤ n+m p := by unfold r at hc;omega
  have h3 : (B p n i).toNat ≤ (C p n j).toNat := by omega
  rw [weight h1 h2 h3,Int.toNat_of_nonneg hb,Int.toNat_of_nonneg (by omega)]
  have hr : (r p n:Int) = 2*((r p n / 2:Nat):Int) + p.s := by omega
  rw [show (n:Int)+m p = (r p n:Int) by unfold r;omega]
  unfold B C base Params.A Params.C
  have he : (m p:Int) = 2*(p.d:Int)+p.e := by unfold m;omega
  rw [hr,he]
  grind


theorem gauss_as_Q {a : Int} (ha : -1 ≤ a) (hb : a ≤ 1) (x : Int) :
    gauss a x = Q (x*(x+a)) := by
  have hs : 0 ≤ x*(x+a) := by
    by_cases hp : 0 < x
    · exact Int.mul_nonneg (by omega) (by omega)
    by_cases hn : x < 0
    · have he : 0 ≤ (-x)*(-(x+a)) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.neg_mul_neg] at he
      exact he
    rw [show x=0 by omega,Int.zero_mul];omega
  unfold gauss
  rw [← Q_nat,Int.toNat_of_nonneg hs]

theorem one_flag (p : Params) (n : Nat) (i j : Int) (hp : r p n % 2 = p.s)
    (hb : 0 ≤ B p n i) (hg : (m p:Int) ≤ C p n j) (hc : C p n j ≤ r p n) (hi : p.ok i j) :
    (flagCount n (m p) (B p n i).toNat (C p n j).toNat : Rat) =
    Q (-(base p n)) * (gauss p.A i * gauss p.C j) *
      (flagFactor n (B p n i).toNat (C p n j).toNat (a p n j) * recip (p.gap i j)) := by
  have hbc : B p n i ≤ C p n j := by unfold Params.ok at hi;unfold B C;omega
  have h1 : (C p n j).toNat - m p ≤ n := by unfold r at hc;omega
  have h2 : (B p n i).toNat ≤ (C p n j).toNat := by omega
  have hz := flag h1 h2 ((B p n i).toNat * (n + m p - (C p n j).toNat)
    + 2*(n+m p) - (B p n i).toNat - (C p n j).toNat)
  have he : a p n j = (C p n j).toNat-m p := by unfold a;omega
  have hg' : p.gap i j = (C p n j).toNat - (B p n i).toNat := by
    unfold Params.gap
    unfold B C at *
    omega
  have hs := p.hs
  have hu := p.he
  rw [he,hg',← hz,gauss_as_Q (a:=p.A) (by unfold Params.A;omega) (by unfold Params.A;omega),
    gauss_as_Q (a:=p.C) (by unfold Params.C;omega) (by unfold Params.C;omega),
    ← Q_add,← Q_add,show -base p n+(i*(i+p.A)+j*(j+p.C)) =
        -(w n (m p) (B p n i).toNat (C p n j).toNat : Int) by
          rw [shifted p n i j hp hb hg hc hi]; omega]
  let r0 := w n (m p) (B p n i).toNat (C p n j).toNat
  let y := (flagCount n (m p) (B p n i).toNat (C p n j).toNat : Rat)
  change y = Q (-(r0:Int)) * (y*q r0)
  rw [Q_neg,Q_nat]
  have := Rat.inv_mul_cancel _ (Rat.ne_of_gt (q_pos r0))
  grind


theorem level (p : Params) (n : Nat) (i j u v : Int) (t : Nat) (hp : r p n % 2 = p.s)
    (hv : valid p n i j u v t) (h1 : p.ok i j) (h2 : p.ok u v) :
    scale p n * finiteWeight p n i j u v t =
      (flagCount n (m p) (B p n i).toNat (C p n j).toNat : Rat) *
      (flagCount n (m p) (B p n u).toNat (C p n v).toNat : Rat) *
      chance n ((C p n j).toNat-m p) ((C p n v).toNat-m p) (p.h j v t) := by
  obtain ⟨a₁,a₂,h₁,h₂,hk,_,_⟩ := offset_id hp hv h1 h2
  obtain ⟨b₁,b₂,g₁,g₂,c₁,c₂⟩ := hv
  have he : a p n j = (C p n j).toNat-m p := by unfold a;omega
  have he' : a p n v = (C p n v).toNat-m p := by unfold a;omega
  have ht : valid p n i j u v t := ⟨b₁,b₂,g₁,g₂,c₁,c₂⟩
  rw [finite_formula,ite_eq_left ht,one_flag p n i j hp b₁ (by omega) c₁ h1,
    one_flag p n u v hp b₂ (by omega) c₂ h2,← he,← he',intersection h₁ h₂ a₁ (by omega),
    show n-a p n j-(a p n v - p.h j v t) = p.k j v t by omega]
  rw [Params.mass,ite_eq_left ⟨h1,h2⟩,Params.bare,scale,
    show -(base p n + base p n) = -base p n + -base p n by omega,Q_add]
  have hh : ∀ x y : Rat, recip n * (x*(P n*y)) = x*y := by
    intro x y
    have := P_cancel n
    grind
  rw [Rat.mul_assoc (Q _ * Q _) (recip n),hh]
  grind


end Dicyclic.FlagScale

end
