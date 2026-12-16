import Mathlib.Analysis.Convex.Hull
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

def ramseyIsTournament {N : ℕ} (orient : Fin N → Fin N → Prop) : Prop :=
  (∀ a, ¬ orient a a) ∧ (∀ a b, a ≠ b → (orient a b ↔ ¬ orient b a))

def ramseyWeighting {N : ℕ} (p : Fin N → ℝ) : Prop :=
  (∀ z, 0 ≤ p z ∧ p z ≤ 1) ∧ Finset.univ.sum p = 1

noncomputable def ramseyWeightOf {N : ℕ} (p : Fin N → ℝ) (V : Fin N → Prop) : ℝ := by
  classical
  exact (Finset.univ.filter V).sum p

noncomputable def ramseyScore {N : ℕ} (T : Fin N → Fin N → Prop)
    (p : Fin N → ℝ) (x : Fin N) : ℝ :=
  ramseyWeightOf p (T x) - ramseyWeightOf p (fun z => T z x)

noncomputable def ramseyDistance {N : ℕ} (T : Fin N → Fin N → Prop)
    (p : Fin N → ℝ) (x y : Fin N) : ℝ :=
  ramseyWeightOf p (fun z => (T x z ∧ ¬ T y z) ∨ (T y z ∧ ¬ T x z))

noncomputable def ramseyBall {N : ℕ} (T : Fin N → Fin N → Prop)
    (p : Fin N → ℝ) (y : Fin N) (radius : ℝ) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun x => ramseyDistance T p x y ≤ radius

def ramseyLemmaTwoOne : Prop :=
  ∀ (N : ℕ) (T : Fin N → Fin N → Prop), ramseyIsTournament T →
    ∀ (L : ℝ), 0 < L → ∀ p : Fin N → ℝ, ramseyWeighting p →
      (∀ z, p z ≤ 1 / L) → ∀ y radius, 0 ≤ radius →
        (ramseyBall T p y radius).sum p ≤ 4 * radius + 2 / L

def ramseyLemmaTwoTwo : Prop :=
  ∀ (N : ℕ) (T : Fin N → Fin N → Prop), ramseyIsTournament T →
    ∀ (L : ℝ), 0 < L → ∀ p : Fin N → ℝ, ramseyWeighting p →
      (∀ z, p z ≤ 1 / L) → ∀ x y, x ≠ y →
        ramseyScore T p y ≤ ramseyScore T p x →
        ramseyDistance T p x y ≤ 2 * ramseyWeightOf p (fun z => T x z ∧ T z y) + 2 / L

def ramseyLemmaTwoThree : Prop :=
  ∀ (N : ℕ) (M : Fin N → Fin N → ℝ), (∀ x y, M x y = -M y x) →
    ∀ S : Set (Fin N → ℝ), S.Finite → S.Nonempty →
      ∃ p ∈ convexHull ℝ S, ∀ q ∈ convexHull ℝ S,
        Finset.univ.sum (fun x => Finset.univ.sum (fun y => q x * M x y * p y)) ≤ 0

def ramseyLemmaTwoFour : Prop :=
  ∀ (N : ℕ) (T : Fin N → Fin N → Prop), ramseyIsTournament T →
    ∀ f : Fin N → ℝ, (∀ z, 0 ≤ f z ∧ f z ≤ 1) →
      ∀ L : ℝ, 0 < L → L ≤ Finset.univ.sum f →
        ∃ p : Fin N → ℝ, ramseyWeighting p ∧ (∀ z, L * p z ≤ f z) ∧
          ∀ x y, 0 < p x → L * p y < f y → ramseyScore T p y ≤ ramseyScore T p x

def ramseyScattered {N : ℕ} (T : Fin N → Fin N → Prop)
    (p : Fin N → ℝ) (L : ℝ) (S : Finset (Fin N)) : Prop :=
  ∀ (y : Fin N) (t : ℕ), (S ∩ ramseyBall T p y ((t : ℝ) / L)).card ≤ t + 1

def ramseyLemmaThreeTwo : Prop :=
  ∀ (N : ℕ) (T : Fin N → Fin N → Prop), ramseyIsTournament T →
    ∀ h : ℕ, 0 < h → ∀ p : Fin N → ℝ, ramseyWeighting p →
      (∀ z, p z ≤ 1 / (12 * (h : ℝ))) →
        ∃ S : Finset (Fin N), S.card = h ∧ (∀ z ∈ S, 0 < p z) ∧
          ramseyScattered T p (12 * (h : ℝ)) S

def ramseyLemmaThreeThree : Prop :=
  ∀ (N n : ℕ) (T : Fin N → Fin N → Prop), ramseyIsTournament T →
    ∀ h : Fin n → ℕ, (∀ i, 0 < h i) → 13 * Finset.univ.sum h ≤ N →
      ∃ (p : Fin n → Fin N → ℝ) (S : Fin n → Finset (Fin N)),
        (∀ i, ramseyWeighting (p i) ∧ (S i).card = h i ∧ (∀ z ∈ S i, 0 < p i z)) ∧
        (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
        (∀ z, Finset.univ.sum (fun i => 12 * (h i : ℝ) * p i z) ≤ 1) ∧
        (∀ i j, i < j → ∀ x ∈ S i, ∀ y ∈ S j, ramseyScore T (p i) y ≤ ramseyScore T (p i) x) ∧
        (∀ i, ramseyScattered T (p i) (12 * (h i : ℝ)) (S i))

def ramseyCandidateSlots {n m N : ℕ} (src dst : Fin m → Fin n)
    (C : Fin n → Finset (Fin N)) (i : Fin n) : Finset (Fin m × Fin N) :=
  Finset.univ.filter fun a => src a.1 = i ∧ a.2 ∈ C (dst a.1)

def ramseyCandidateGood {m N : ℕ} (T : Fin N → Fin N → Prop)
    (p : Fin N → ℝ) (L : ℝ) (Y : Finset (Fin m × Fin N)) (x : Fin N) : Prop :=
  ∀ F ⊆ Y, (F.card : ℝ) ≤ L / 4 *
    ramseyWeightOf p (fun z => ∃ a ∈ F, T x z ∧ T z a.2)

noncomputable def ramseyBadCandidates {m N : ℕ} (T : Fin N → Fin N → Prop)
    (p : Fin N → ℝ) (L : ℝ) (Y : Finset (Fin m × Fin N)) (S : Finset (Fin N)) :
    Finset (Fin N) := by
  classical
  exact S.filter fun x => ¬ ramseyCandidateGood T p L Y x

def ramseyClaimFourOne : Prop :=
  ∀ (n m N : ℕ) (T : Fin N → Fin N → Prop), ramseyIsTournament T →
    ∀ (src dst : Fin m → Fin n), (∀ arc, src arc < dst arc) →
      ∀ (i : Fin n) (S : Finset (Fin N)) (C : Fin n → Finset (Fin N))
        (p : Fin N → ℝ),
        (∀ j, i < j → (C j).card = 2 ∧ Disjoint S (C j)) →
        ramseyWeighting p →
        let r := (Finset.univ.filter (fun a => src a = i)).card
        let L := 12 * ((42 * r + 2 : ℕ) : ℝ)
        S.card = 42 * r + 2 →
        (∀ z, p z ≤ 1 / L) →
        ramseyScattered T p L S →
        (∀ j, i < j → ∀ x ∈ S, ∀ y ∈ C j, ramseyScore T p y ≤ ramseyScore T p x) →
        (ramseyBadCandidates T p L (ramseyCandidateSlots src dst C i) S).card ≤ 42 * r

noncomputable def ramseyHallFixtures {n m N : ℕ} (src dst : Fin m → Fin n)
    (C : Fin n → Finset (Fin N)) : Finset (Sum (Fin n) (Fin m × Fin N × Fin N)) := by
  classical
  exact Finset.univ.filter fun w =>
    match w with
    | Sum.inl _ => True
    | Sum.inr (a, x, y) => x ∈ C (src a) ∧ y ∈ C (dst a)

def ramseyHallNeighbor {n m N : ℕ} (T : Fin N → Fin N → Prop)
    (C : Fin n → Finset (Fin N)) (w : Sum (Fin n) (Fin m × Fin N × Fin N))
    (z : Fin N) : Prop :=
  match w with
  | Sum.inl i => z ∈ C i
  | Sum.inr (_, x, y) => T x z ∧ T z y

noncomputable def ramseyHallNeighborhood {n m N : ℕ} (T : Fin N → Fin N → Prop)
    (C : Fin n → Finset (Fin N)) (Q : Finset (Sum (Fin n) (Fin m × Fin N × Fin N))) :
    Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun z => ∃ w ∈ Q, ramseyHallNeighbor T C w z

def ramseyClaimFourTwo : Prop :=
  ∀ (n m N : ℕ) (T : Fin N → Fin N → Prop), ramseyIsTournament T →
    ∀ (src dst : Fin m → Fin n), (∀ arc, src arc < dst arc) →
      ∀ (C : Fin n → Finset (Fin N)) (p : Fin n → Fin N → ℝ),
        (∀ i, (C i).card = 2 ∧ ramseyWeighting (p i)) →
        (∀ i j, i ≠ j → Disjoint (C i) (C j)) →
        let L := fun i => 12 * ((42 * (Finset.univ.filter (fun a => src a = i)).card + 2 : ℕ) : ℝ)
        (∀ z, Finset.univ.sum (fun i => L i * p i z) ≤ 1) →
        (∀ i, ∀ x ∈ C i, ramseyCandidateGood T (p i) (L i)
          (ramseyCandidateSlots src dst C i) x) →
        ∀ Q ⊆ ramseyHallFixtures src dst C, Q.card ≤ (ramseyHallNeighborhood T C Q).card

def wishpool_target_prop : Prop := ramseyLemmaTwoFour
