module

public import Proofs.adelic_height_formula

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField IsDedekindDomain

private lemma finset_sum_cast_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma tsum_to_ennreal_eq_finset_sum_nonneg {ι : Type*} (t : ι → ℝ) (S : Finset ι) (hS : ∀ i ∉ S, t i = 0) :
    ((∑' i, ((t i : EReal)).toENNReal : ENNReal) : EReal) = ((∑ i ∈ S, max (t i) 0 : ℝ) : EReal) := by
  have h₁ : ∀ i, ((t i : EReal)).toENNReal = ENNReal.ofReal (max (t i) 0) := fun i => by
    rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    rcases le_total (t i) 0 with h | h
    · simp [h, ENNReal.ofReal_of_nonpos]
    · simp [h]
  simp only [h₁]
  rw [tsum_eq_sum (s := S) (fun i hi => by simp [hS i hi]),
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ => le_max_right _ _), EReal.coe_ennreal_ofReal,
    max_eq_left (Finset.sum_nonneg fun i _ => le_max_right _ _)]

private lemma tsum_to_ennreal_diff_eq_finsupp_tsum {ι : Type*} (t : ι → ℝ) (ht : (Function.support t).Finite) :
    ((∑' i, ((t i : EReal)).toENNReal : ENNReal) : EReal) -
        ((∑' i, (-(t i : EReal)).toENNReal : ENNReal) : EReal) = ((∑ᶠ i, t i : ℝ) : EReal) := by
  set S := ht.toFinset with h_s_def_3
  have hS : ∀ i ∉ S, t i = 0 := fun i hi => by
    simpa [h_s_def_3, Function.mem_support] using hi
  have hneg : ∀ i, -(t i : EReal) = ((-t i : ℝ) : EReal) := fun i => (EReal.coe_neg _).symm
  simp only [hneg]
  rw [tsum_to_ennreal_eq_finset_sum_nonneg t S hS, tsum_to_ennreal_eq_finset_sum_nonneg (fun i => -t i) S (fun i hi => by simp [hS i hi]),
    ← EReal.coe_sub, ← Finset.sum_sub_distrib, finsum_eq_sum_of_support_subset t (s := S)
      fun i hi => by_contra fun h => hi (hS i h)]
  simp only [max_zero_sub_eq_self]

public theorem adelic_degree_formula_main_theorem : adelic_degree_formula := by
  intro g L K _ _ _ _ m hreg hfin complex_sign_to_zmod2
  set t : HeightOneSpectrum (𝓞 L) → ℝ := fun w => (m.global_height_at_place w).toReal with t_def
  have hF : ∀ w, m.global_height_at_place w = (t w : EReal) :=
    fun w => (EReal.coe_toReal (complex_sign_to_zmod2 w).1 (complex_sign_to_zmod2 w).2).symm
  have ht : (Function.support t).Finite :=
    hfin.subset fun w hw => by
      simp only [Function.mem_support, t_def] at hw ⊢
      intro h
      exact hw (by rw [h, EReal.toReal_zero])
  have sum_finite_places : m.total_height_sum = ((∑ᶠ w, t w : ℝ) : EReal) := by
    unfold transcendence_basis_data_gaussian_theta_transformations.total_height_sum
    simp only [hF]
    exact tsum_to_ennreal_diff_eq_finsupp_tsum t ht
  have gauss_theta_result : ∀ s : L →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.embedding_weight_integral s) =
      (((1 / 2 : ℝ) * Real.log (m.embedding_weight_integral s).toReal : ℝ) : EReal) := fun s => by
    rw [ENNReal.log_pos_real (hreg s).1.ne' (hreg s).2.ne, ← EReal.coe_mul]
  unfold transcendence_basis_data_gaussian_theta_transformations.adjusted_height
  rw [sum_finite_places, Finset.sum_congr rfl fun s _ => gauss_theta_result s, ← finset_sum_cast_ereal, ← EReal.coe_add,
    ← EReal.coe_neg]

end bounded_height_framework_2.gaussian_theta_transformations
