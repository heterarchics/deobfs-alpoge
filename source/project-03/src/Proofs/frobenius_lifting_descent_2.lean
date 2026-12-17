module
public import Proofs.frobenius_lifting_2

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

open geometric_setup_linear_recurrence_and_polynomial_bounds

variable {p g n n' : ℕ} {ι B S R K B' S' R' K' : Type} [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S'] [CommRing R']
  [CommRing K'] [Algebra B' S'] [Algebra R' K']

private theorem derivation_pth_power_simplification [Fact p.Prime] [CharP K' p] (D : Derivation R' K' K')
    (x y : K') : D (x ^ p * y) = x ^ p * D y := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K',
    CharP.cast_eq_zero, zero_smul, smul_zero, add_zero, smul_eq_mul]

private theorem derivation_algebraMap_leibniz (D : Derivation R' K' K') (r : R') (x : K') :
    D (algebraMap R' K' r * x) = algebraMap R' K' r * D x := by
  rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def]

private theorem double_sum_exchange_descent_data_frobenius_lifting {α β T : Type} [CommRing T] [Fintype α] [Fintype β]
    (f : α → T) (x : β → T) (q : α → β → T) :
    ∑ i, f i * ∑ a, x a * q i a = ∑ a, x a * ∑ i, f i * q i a := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {𝒟 : geometric_setup_linear_recurrence_and_polynomial_bounds g n n' ι B S R K} {h_base_changed_data : geometric_setup_linear_recurrence_and_polynomial_bounds g n n' ι B' S' R' K'}

private theorem field_pth_power_expansion [Fact p.Prime] [CharP K' p] (φ : 𝒟.morphism_of_descent_data h_base_changed_data) (c : Fin g)
    (z : K) : h_base_changed_data.field c (φ.onFun z) ^ p =
      ∑ a, algebraMap R' K' (φ.matrix c a) ^ p * φ.onFun (𝒟.field a z) ^ p := by
  rw [φ.field_action_eq, sum_pow_char]
  simp [Algebra.smul_def, mul_pow]

private theorem linear_independence_powers_root [Fact p.Prime] [CharP K' p] (𝒟 : geometric_setup_linear_recurrence_and_polynomial_bounds g n n' ι B S R K)
    (ρ : S →+* K') (X : Fin g → K') (hX : ∀ v, ∑ a, ρ (𝒟.derivation_family a v) ^ p * X a = 0)
    (a : Fin g) : X a = 0 := by
  obtain ⟨m, u, v, -, hd⟩ := 𝒟.dual 𝒟.origin a
  have key : X a = ∑ i, ρ (u i) ^ p * ∑ b, ρ (𝒟.derivation_family b (v i)) ^ p * X b := by
    simp_rw [Finset.mul_sum, ← mul_assoc, ← mul_pow, ← map_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← sum_pow_char, ← map_sum, hd]
    simp [apply_ite ρ, ite_pow, (Fact.out : p.Prime).ne_zero]
  rw [key]
  simp [hX]

theorem xi_implies_transport_condition_descent_data_frobenius_lifting : module_relation_implication := by
  intro h_20 p _ g n n' ι B S R K B' S' R' K' I _ _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒟 h_base_changed_data φ ε δ ϖ ε' δ'
    h_param_14 t w hϖ hφ hε hδ a
  choose group_convolution_lift hlift group_convolution_form using hϖ
  obtain ⟨η, hη, valuation_approx_bound, h_phi_component, h_eta_property⟩ := hφ
  let h : S → K' := fun v =>
    algebraMap R' K' w * η v - ∑ i, algebraMap R' K' (t i) * φ.onFun (group_convolution_lift i v)
  have h_sum_eq_9 : p_derivative_structure p (φ.onFun.comp 𝒟.red) 0 h := by
    have := (hη.fourier_series_smul (algebraMap R' K' w)).sub_2 (p_derivative_structure.finsum_x Finset.univ
      (fun i => algebraMap R' K' (t i)) _ _ fun i _ => (hlift i).p_derivative_structure_2.map φ.onFun)
    convert this using 1
    simp only [φ.map_alg_hom_2, ← map_mul, ← map_sum, hε, sub_self]
  have hB : ∀ b, h (algebraMap B S b) = 0 := fun b => by
    simp only [h, valuation_approx_bound, (hlift _).map_algebraMap, φ.map_alg_hom_2, ← map_mul, ← map_sum,
      hδ, sub_self]
  obtain ⟨γ, exp_nilpotent_intertiner, h_deg⟩ := h_20 p g n n' ι B S R K K' 𝒟 (φ.onFun.comp 𝒟.red) h h_sum_eq_9 hB
  have hγ : γ a ∈ h_base_changed_data.degree_submodule n := fun c => by
    obtain ⟨m, u, v, huv, hd⟩ := 𝒟.dual c a
    rw [h_deg a m u v hd, Finset.mul_sum]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [mul_left_comm]
    refine mul_mem (pow_mem (φ.maps_tpp c _ (𝒟.red_in_teichmuller_prod c _ (huv i).1)) p) ?_
    simp only [h, mul_sub, Finset.mul_sum, mul_left_comm (h_base_changed_data.pole c ^ n)]
    refine sub_mem (mul_mem (algebraMap_mem _ _) (h_phi_component c _ (huv i).2))
      (Subalgebra.sum_mem _ fun j _ => mul_mem (algebraMap_mem _ _) ?_)
    rw [← φ.pole_map_eq, ← map_pow, ← map_mul]
    exact φ.maps_tpp c _ ((hlift j).pole_mul_in_tichmuller c _ (huv i).2)
  have hx : ∀ v a', φ.onFun.comp 𝒟.red (𝒟.derivation_family a' v) = φ.onFun (𝒟.field a' (𝒟.red v)) :=
    fun v a' => by rw [RingHom.comp_apply, 𝒟.field_red_commutes]
  have hε' : ∑ i, algebraMap R' K' (t i) * algebraMap R' K' (φ.map_coeff_addHom (ε i)) =
      algebraMap R' K' w * algebraMap R' K' ε' := by
    simp only [← map_mul, ← map_sum, hε]
  have key : ∀ v b, ∑ a', φ.onFun.comp 𝒟.red (𝒟.derivation_family a' v) ^ p *
      (algebraMap R' K' w * ∑ c, algebraMap R' K' (φ.matrix c a') ^ p * (h_param_14 c : Fin g → K') b -
        ∑ i, algebraMap R' K' (t i) *
          ∑ d, algebraMap R' K' (φ.matrix b d) * φ.onFun ((ϖ i a' : Fin g → K) d) -
        h_base_changed_data.field b (γ a')) = 0 := by
    intro v b
    simp only [hx]
    have e1 : h_base_changed_data.field b (h v) = algebraMap R' K' w * h_base_changed_data.field b (η v) -
        ∑ i, algebraMap R' K' (t i) * h_base_changed_data.field b (φ.onFun (group_convolution_lift i v)) := by
      simp only [h, map_sub, map_sum, derivation_algebraMap_leibniz]
    have e2 : h_base_changed_data.field b (h v) =
        ∑ a', φ.onFun (𝒟.field a' (𝒟.red v)) ^ p * h_base_changed_data.field b (γ a') := by
      rw [exp_nilpotent_intertiner v, map_sum]
      simp only [derivation_pth_power_simplification, hx]
    have eval_rename_sum_inr_eq_aeval_map : ∀ i, h_base_changed_data.field b (φ.onFun (group_convolution_lift i v)) + algebraMap R' K' (φ.map_coeff_addHom (ε i)) *
        φ.onFun (𝒟.red v) ^ (p - 1) * h_base_changed_data.field b (φ.onFun (𝒟.red v)) =
        ∑ a', φ.onFun (𝒟.field a' (𝒟.red v)) ^ p *
          ∑ d, algebraMap R' K' (φ.matrix b d) * φ.onFun ((ϖ i a' : Fin g → K) d) := by
      intro i
      rw [φ.field_action_eq, φ.field_action_eq]
      simp only [Algebra.smul_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      have := congrArg φ.onFun (group_convolution_form i v d)
      simp only [map_add, map_mul, map_pow, map_sum, φ.map_alg_hom_2] at this
      simp only [mul_left_comm _ (algebraMap R' K' (φ.matrix b d)), ← Finset.mul_sum]
      linear_combination algebraMap R' K' (φ.matrix b d) * this
    have final_cond : ∑ i, algebraMap R' K' (t i) * h_base_changed_data.field b (φ.onFun (group_convolution_lift i v)) =
        ∑ i, algebraMap R' K' (t i) * ∑ a', φ.onFun (𝒟.field a' (𝒟.red v)) ^ p *
          ∑ d, algebraMap R' K' (φ.matrix b d) * φ.onFun ((ϖ i a' : Fin g → K) d) -
        (∑ i, algebraMap R' K' (t i) * algebraMap R' K' (φ.map_coeff_addHom (ε i))) *
          (φ.onFun (𝒟.red v) ^ (p - 1) * h_base_changed_data.field b (φ.onFun (𝒟.red v))) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← eval_rename_sum_inr_eq_aeval_map i]; ring
    have bounded_rational_projection_from_linear_map : ∑ c, h_base_changed_data.field c (φ.onFun (𝒟.red v)) ^ p * (h_param_14 c : Fin g → K') b =
        ∑ a', φ.onFun (𝒟.field a' (𝒟.red v)) ^ p *
          ∑ c, algebraMap R' K' (φ.matrix c a') ^ p * (h_param_14 c : Fin g → K') b := by
      simp only [field_pth_power_expansion, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have bounded_height_and_index_main_implication := double_sum_exchange_descent_data_frobenius_lifting (fun i => algebraMap R' K' (t i))
      (fun a' => φ.onFun (𝒟.field a' (𝒟.red v)) ^ p)
      fun i a' => ∑ d, algebraMap R' K' (φ.matrix b d) * φ.onFun ((ϖ i a' : Fin g → K) d)
    simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (algebraMap R' K' w),
      ← Finset.mul_sum]
    linear_combination bounded_height_and_index_main_implication + e2 - e1 + final_cond - (φ.onFun (𝒟.red v) ^ (p - 1) *
      h_base_changed_data.field b (φ.onFun (𝒟.red v))) * hε' - algebraMap R' K' w * h_eta_property v b -
      algebraMap R' K' w * bounded_rational_projection_from_linear_map
  refine ⟨⟨γ a, hγ⟩, ?_⟩
  ext b
  have hX := linear_independence_powers_root 𝒟 _ _ (key · b) a
  simp only [SetLike.val_smul, AddSubmonoidClass.coe_finsetSum, Algebra.smul_def, map_pow,
    Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Pi.algebraMap_apply,
    morphism_of_descent_data.push, SetLike.mk_smul_mk, derivation_map_descent_data_morphisms_pole_submodules, LinearMap.coe_mk, AddHom.coe_mk,
    Submodule.coe_add, Pi.add_apply]
  linear_combination hX

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting
