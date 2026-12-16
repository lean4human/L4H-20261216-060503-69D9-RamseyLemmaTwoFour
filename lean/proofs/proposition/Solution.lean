import Target
import Mathlib.Topology.Sion
import Mathlib.Tactic

open Finset

theorem ramsey_weight_eq {N : ℕ} (p : Fin N → ℝ) (V : Fin N → Prop) [DecidablePred V] :
    ramseyWeightOf p V = ∑ z, if V z then p z else 0 := by
  classical
  rw [ramseyWeightOf, Finset.sum_filter]
  exact Finset.sum_congr rfl fun z _ => by congr

theorem ramsey_score_eq {N : ℕ} (T : Fin N → Fin N → Prop) [DecidableRel T]
    (p : Fin N → ℝ) (x : Fin N) :
    ramseyScore T p x = ∑ z, ((if T x z then 1 else 0) - (if T z x then 1 else 0)) * p z := by
  rw [ramseyScore, ramsey_weight_eq, ramsey_weight_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> ring

theorem ramsey_skew {N : ℕ} (M : Fin N → Fin N → ℝ) (hM : ∀ x y, M x y = -M y x)
    (p : Fin N → ℝ) : ∑ x, p x * ∑ y, M x y * p y = 0 := by
  have h : ∑ x, p x * ∑ y, M x y * p y = -∑ x, p x * ∑ y, M x y * p y := by
    calc ∑ x, p x * ∑ y, M x y * p y = ∑ x, ∑ y, p x * (M x y * p y) :=
          Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
      _ = ∑ y, ∑ x, p x * (M x y * p y) := Finset.sum_comm
      _ = ∑ y, -(p y * ∑ x, M y x * p x) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hM x y]
          ring
      _ = -∑ x, p x * ∑ y, M x y * p y := Finset.sum_neg_distrib _
  linarith

theorem ramsey_saddle {N : ℕ} (M : Fin N → Fin N → ℝ) (hM : ∀ x y, M x y = -M y x)
    (S : Set (Fin N → ℝ)) (hne : S.Nonempty) (hc : IsCompact S) (hv : Convex ℝ S) :
    ∃ p ∈ S, ∀ q ∈ S, ∑ x, q x * ∑ y, M x y * p y ≤ 0 := by
  obtain ⟨g, hg⟩ : ∃ g : (Fin N → ℝ) → (Fin N → ℝ) → ℝ,
      ∀ p q, g p q = ∑ x, q x * ∑ y, M x y * p y := ⟨_, fun _ _ => rfl⟩
  have hcp : ∀ q, Continuous fun p => g p q := fun q => by
    simp only [hg]
    fun_prop
  have hcq : ∀ p, Continuous fun q => g p q := fun p => by
    simp only [hg]
    fun_prop
  have haddp : ∀ a b : ℝ, ∀ p p' q, g (a • p + b • p') q = a * g p q + b * g p' q := by
    intro a b p p' q
    simp only [hg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have haddq : ∀ a b : ℝ, ∀ p q q', g p (a • q + b • q') = a * g p q + b * g p q' := by
    intro a b p q q'
    simp only [hg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hqc : ∀ q ∈ S, QuasiconvexOn ℝ S fun p => g p q := fun q _ =>
    ConvexOn.quasiconvexOn ⟨hv, fun p _ p' _ a b _ _ _ => by
      simp only [smul_eq_mul]
      exact (haddp a b p p' q).le⟩
  have hqv : ∀ p ∈ S, QuasiconcaveOn ℝ S fun q => g p q := fun p _ =>
    ConcaveOn.quasiconcaveOn ⟨hv, fun q _ q' _ a b _ _ _ => by
      simp only [smul_eq_mul]
      exact (haddq a b p q q').ge⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Sion.exists_isSaddlePointOn hne hv hc
    (fun q _ => (hcp q).lowerSemicontinuous.lowerSemicontinuousOn S) hqc hv hne hc
    (fun p _ => (hcq p).upperSemicontinuous.upperSemicontinuousOn S) hqv
  refine ⟨a, ha, fun q hq => ?_⟩
  have h := hab b hb q hq
  have h0 : g b b = 0 := by
    rw [hg]
    exact ramsey_skew M hM b
  rw [← hg]
  exact h.trans h0.le

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro N T hT f hf L hL hLf
  obtain ⟨S, hS⟩ : ∃ S : Set (Fin N → ℝ), ∀ p, p ∈ S ↔
      (∀ z, 0 ≤ p z) ∧ (∀ z, L * p z ≤ f z) ∧ ∑ z, p z = 1 := ⟨{p | _}, fun _ => Iff.rfl⟩
  have hF : 0 < ∑ z, f z := hL.trans_le hLf
  have hne : S.Nonempty := by
    refine ⟨fun z => f z / ∑ w, f w, (hS _).2 ⟨fun z => div_nonneg (hf z).1 hF.le, fun z => ?_, ?_⟩⟩
    · rw [← mul_div_assoc, div_le_iff₀ hF, mul_comm]
      exact mul_le_mul_of_nonneg_left hLf (hf z).1
    · rw [← Finset.sum_div, div_self hF.ne']
  have hv : Convex ℝ S := by
    intro p hp q hq a b ha hb hab
    rw [hS] at hp hq ⊢
    refine ⟨fun z => ?_, fun z => ?_, ?_⟩
    · exact add_nonneg (mul_nonneg ha (hp.1 z)) (mul_nonneg hb (hq.1 z))
    · have h1 := mul_le_mul_of_nonneg_left (hp.2.1 z) ha
      have h2 := mul_le_mul_of_nonneg_left (hq.2.1 z) hb
      calc L * (a • p + b • q) z = a * (L * p z) + b * (L * q z) := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
        _ ≤ a * f z + b * f z := add_le_add h1 h2
        _ = f z := by rw [← add_mul, hab, one_mul]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2.2, hq.2.2]
      linarith
  have hle1 : ∀ p ∈ S, ∀ z, p z ≤ 1 := by
    intro p hp z
    rw [hS] at hp
    rw [← hp.2.2]
    exact Finset.single_le_sum (fun w _ => hp.1 w) (Finset.mem_univ z)
  have hc : IsCompact S := by
    refine (isCompact_univ_pi fun _ : Fin N => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      ?_ fun p hp z _ => ⟨((hS p).1 hp).1 z, hle1 p hp z⟩
    have e : S = (⋂ z, {p | 0 ≤ p z}) ∩ ((⋂ z, {p | L * p z ≤ f z}) ∩ {p | ∑ z, p z = 1}) := by
      ext p
      simp [hS]
    rw [e]
    refine (isClosed_iInter fun z => isClosed_le continuous_const (continuous_apply z)).inter
      ((isClosed_iInter fun z => isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const))
  obtain ⟨p, hp, hpq⟩ := ramsey_saddle
    (fun x y => (if T x y then (1 : ℝ) else 0) - (if T y x then 1 else 0))
    (fun x y => by ring) S hne hc hv
  have hp' := (hS p).1 hp
  refine ⟨p, ⟨fun z => ⟨hp'.1 z, hle1 p hp z⟩, hp'.2.2⟩, hp'.2.1, fun x y hx hy => ?_⟩
  by_cases hxy : x = y
  · rw [hxy]
  simp only [← ramsey_score_eq] at hpq
  have h0 : ∑ z, p z * ramseyScore T p z = 0 := by
    simp only [ramsey_score_eq]
    exact ramsey_skew _ (fun x y => by ring) p
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε > 0, ε ≤ p x ∧ L * (p y + ε) ≤ f y := by
    refine ⟨min (p x) ((f y - L * p y) / L), lt_min hx (div_pos (sub_pos.2 hy) hL),
      min_le_left _ _, ?_⟩
    have h := mul_le_mul_of_nonneg_left (min_le_right (p x) ((f y - L * p y) / L)) hL.le
    rw [mul_div_cancel₀ _ hL.ne'] at h
    rw [mul_add]
    linarith
  obtain ⟨q, hq⟩ : ∃ q : Fin N → ℝ, ∀ z, q z =
      p z - (if z = x then ε else 0) + (if z = y then ε else 0) := ⟨_, fun _ => rfl⟩
  have hqS : q ∈ S := by
    refine (hS q).2 ⟨fun z => ?_, fun z => ?_, ?_⟩
    · rw [hq]
      have := hp'.1 z
      split_ifs with h1 h2 h2
      · exact absurd (h1.symm.trans h2) hxy
      · rw [h1]
        linarith
      · linarith
      · linarith
    · rw [hq]
      have := hp'.2.1 z
      split_ifs with h1 h2 h2
      · exact absurd (h1.symm.trans h2) hxy
      · nlinarith
      · rw [h2]
        linarith
      · linarith
    · simp only [hq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp [hp'.2.2]
  have h := hpq q hqS
  have e : ∑ z, q z * ramseyScore T p z = ε * (ramseyScore T p y - ramseyScore T p x) := by
    have e1 : ∀ z, q z * ramseyScore T p z = p z * ramseyScore T p z -
        (if z = x then ε * ramseyScore T p z else 0) +
        (if z = y then ε * ramseyScore T p z else 0) := by
      intro z
      rw [hq]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun z _ => e1 z, Finset.sum_add_distrib, Finset.sum_sub_distrib, h0]
    simp
    ring
  rw [e] at h
  by_contra hlt
  push Not at hlt
  have := mul_pos hε (sub_pos.2 hlt)
  linarith
