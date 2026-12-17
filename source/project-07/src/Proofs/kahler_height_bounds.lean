module
public import Proofs.integral_lift_descent_bounds
import Proofs.kahler_differential_bound
import Proofs.bivariate_taylor_divisibility
import Proofs.resultant_degree_bounds_3
import Proofs.smooth_point_valuation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

open bounded_height_framework.valuation_transcendence_main bounded_height_framework.valuation_transcendence_main.kahler_differential_main in
private theorem height_bound_polynomial_system_heights_valuations_kahler {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {G : F[X][X]} {t y : K} {n : ℕ} (hC : transcendental_extension_with_trivial_residues_heights_valuations_kahler F K) (hM : valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t y)
    (total_coeff_degree : bounded_bivariate_polynomial G n) : kaehler_differential_rank F K ≤ n * (2 * n ^ 2 + 1) := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have ht : Transcendental F t := hM.transcendental
  have : FiniteDimensional F⟮t⟯ K := finite_dimensional_from_embedding_condition hM
  have : Algebra.IsSeparable F⟮t⟯ K := Algebra.IsSeparable.of_integral _ _
  have hK : intermediate_field_condition F K := main_result_constructive hC hM
  have height_of_finite_family_nonneg : t ≠ 0 := fun h ↦ ht (h ▸ isAlgebraic_zero)
  have h_injective_2 := transcendental_iff_injective.1 ht
  have h_min_spec : G ≠ 0 := ne_zero_of_natDegree_gt hM.natDegree_pos
  have lead_coeff_ne_zero : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h_min_spec
  have hmem : ∀ p : F[X], aeval t p ∈ F⟮t⟯ := fun p ↦
    IntermediateField.algebra_adjoin_le_adjoin F _
      (Polynomial.aeval_mem_adjoin_singleton F (x := t) (p := p))
  have leading_coeff_ne_zero : aeval t G.leadingCoeff ≠ 0 := fun h ↦ lead_coeff_ne_zero (h_injective_2 (h.trans (map_zero _).symm))
  set z := aeval t G.leadingCoeff * y with hz
  have hzint : IsIntegral (Algebra.adjoin F ({t} : Set K)) z := integral_element_from_bivariate_vanishing ht G hM.root
  have hgen : IntermediateField.adjoin F⟮t⟯ ({z} : Set K) = ⊤ :=
    adjoin_nonzero_scalar_generates_top (hmem _) leading_coeff_ne_zero (adjoin_k_t_y_is_top hM)
  set δ := aeval z (derivative (minpoly F⟮t⟯ z)) with hδ
  have h_delta_nonneg : δ ≠ 0 :=
    (Algebra.IsSeparable.isSeparable F⟮t⟯ z).aeval_derivative_ne_zero (minpoly.aeval F⟮t⟯ z)
  have total_degree_le_g : (minpoly F⟮t⟯ z).natDegree = G.natDegree := by
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral z), hgen,
      IntermediateField.finrank_top', hM.natDegree_eq]
  obtain ⟨lt, h_valuation_bound_6, hlt⟩ := nonzero_fibonacci_coefficient hK ht
  have finite_dim_alg_closure : ∀ w ∈ valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_submodule_heights_valuations_kahler F K, δ ^ 2 * lt w ∈ elements_in_all_valuation_rings_containing_t F K t :=
    fun w hw O hO t_in_o ↦ kahler_differential_valuation_bound ht hzint hgen lt h_valuation_bound_6 hw hO t_in_o
  have hu : Transcendental F t⁻¹ := fun h ↦ ht (by simpa using h.inv)
  have heq : F⟮t⁻¹⟯ = F⟮t⟯ := le_antisymm
    (IntermediateField.adjoin_simple_le_iff.2
      (inv_mem (IntermediateField.mem_adjoin_simple_self F t)))
    (IntermediateField.adjoin_simple_le_iff.2
      (by simpa using inv_mem (IntermediateField.mem_adjoin_simple_self F t⁻¹)))
  have : FiniteDimensional F⟮t⁻¹⟯ K := by rw [heq]; infer_instance
  obtain ⟨lie_subalgebra_from_embedding, h_exp_bounds, -⟩ := nonzero_fibonacci_coefficient hK hu
  have h_diff_det_2 : lie_subalgebra_from_embedding (KaehlerDifferential.D F K t) = -t ^ 2 := by
    have h0 : (0 : Ω[K⁄F]) =
        t • KaehlerDifferential.D F K t⁻¹ + t⁻¹ • KaehlerDifferential.D F K t := by
      rw [← Derivation.leibniz, mul_inv_cancel₀ height_of_finite_family_nonneg, Derivation.map_one_eq_zero]
    have h1 := congrArg lie_subalgebra_from_embedding h0
    rw [map_zero, map_add, map_smul, map_smul, h_exp_bounds, smul_eq_mul, smul_eq_mul] at h1
    have h2 : t⁻¹ * lie_subalgebra_from_embedding (KaehlerDifferential.D F K t) = -t := by linear_combination -h1
    calc lie_subalgebra_from_embedding (KaehlerDifferential.D F K t)
        = t * (t⁻¹ * lie_subalgebra_from_embedding (KaehlerDifferential.D F K t)) := by field_simp
      _ = -t ^ 2 := by rw [h2]; ring
  have hlu : ∀ w, lie_subalgebra_from_embedding w = -t ^ 2 * lt w := by
    intro w
    conv_lhs => rw [hlt w]
    rw [map_smul, h_diff_det_2, smul_eq_mul, mul_comm]
  have h_c0 : IntermediateField.AdjoinSimple.gen F t ≠ 0 := fun h ↦
    height_of_finite_family_nonneg (by simpa using congrArg ((↑) : F⟮t⟯ → K) h)
  set c : F⟮t⟯ := (IntermediateField.AdjoinSimple.gen F t ^ n)⁻¹ with hc
  have h_alg_map_in_e : (c : K) = (t ^ n)⁻¹ := by simp [c]
  have hc0 : c ≠ 0 := inv_ne_zero (pow_ne_zero _ h_c0)
  set θ := c • z with hθ
  have h_bounded_alg_dep : θ = (t ^ n)⁻¹ * z := by rw [hθ, Algebra.smul_def, ← h_alg_map_in_e]; rfl
  have h_y_prop : IsIntegral (Algebra.adjoin F ({t⁻¹} : Set K)) θ := by
    have h := integral_element_from_bivariate_vanishing hu (reflect_bivariate n G)
      (by rw [reflect_bivariate_eval_inverse height_of_finite_family_nonneg total_coeff_degree.2, hM.root, zero_div])
    rw [reflect_bivariate_leading_coeff h_min_spec,
      reflect_eval_inverse (p := G.leadingCoeff) height_of_finite_family_nonneg (total_coeff_degree.2 G.natDegree)] at h
    rw [h_bounded_alg_dep, hz]
    convert h using 1
    field_simp
  have adjoin_theta_eq_top : IntermediateField.adjoin F⟮t⟯ ({θ} : Set K) = ⊤ := by
    rw [h_bounded_alg_dep]
    exact adjoin_nonzero_scalar_generates_top (inv_mem (pow_mem (IntermediateField.mem_adjoin_simple_self F t) n))
      (inv_ne_zero (pow_ne_zero _ height_of_finite_family_nonneg)) hgen
  set δ' := aeval θ (derivative (minpoly F⟮t⟯ θ)) with h_delta_prime_bound
  have hrel : δ = (t ^ n) ^ (G.natDegree - 1) * δ' := by
    have h1 : minpoly F⟮t⟯ θ = (minpoly F⟮t⟯ z).scaleRoots c :=
      IsIntegrallyClosed.minpoly_smul hc0 (Algebra.IsIntegral.isIntegral z)
    have h2 := derivative_scale_roots_identity (minpoly F⟮t⟯ z) c z
    rw [← h1, total_degree_le_g] at h2
    simp only [Algebra.smul_def, map_pow] at h2
    change (c : K) * δ' = (c : K) ^ G.natDegree * δ at h2
    rw [h_alg_map_in_e] at h2
    obtain ⟨e, he⟩ : ∃ e, G.natDegree = e + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos hM.natDegree_pos).symm⟩
    rw [he, pow_succ] at h2
    rw [he, Nat.add_sub_cancel]
    have hT : t ^ n ≠ 0 := pow_ne_zero _ height_of_finite_family_nonneg
    have h3 : δ' = ((t ^ n)⁻¹) ^ e * δ := mul_left_cancel₀ (inv_ne_zero hT) (by rw [h2]; ring)
    rw [h3, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hT, one_pow, one_mul]
  set M := 2 * n ^ 2 with hM2
  have hinf : ∀ w ∈ valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_submodule_heights_valuations_kahler F K, δ ^ 2 * lt w * (t ^ M)⁻¹ ∈ elements_in_all_valuation_rings_not_containing_t F K t := by
    intro w hw O hO t_in_o
    have valuation_inv_mem : t⁻¹ ∈ O := (O.mem_or_inv_mem t).resolve_left t_in_o
    have h := kahler_differential_valuation_bound_intermediate hu heq h_y_prop adjoin_theta_eq_top lie_subalgebra_from_embedding h_exp_bounds hw hO valuation_inv_mem
    have hle : 2 * n * (G.natDegree - 1) ≤ M := by
      calc 2 * n * (G.natDegree - 1) ≤ 2 * n * n := Nat.mul_le_mul_left _ (by have := total_coeff_degree.1; omega)
        _ = M := by rw [hM2]; ring
    obtain ⟨j, hj⟩ : ∃ j, 2 * n * (G.natDegree - 1) + j = M + 2 :=
      ⟨M + 2 - 2 * n * (G.natDegree - 1), by omega⟩
    have house_pow_le_pow_house : t ^ M * t ^ 2 = ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * t ^ j := by
      rw [← pow_add, ← hj, pow_add, ← pow_mul, ← pow_mul]
      congr 2
      ring
    have hinv : ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * (t ^ M)⁻¹ = t ^ 2 * (t ^ j)⁻¹ := by
      calc ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * (t ^ M)⁻¹
          = ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * t ^ j * (t ^ j)⁻¹ * (t ^ M)⁻¹ := by field_simp
        _ = t ^ M * t ^ 2 * (t ^ j)⁻¹ * (t ^ M)⁻¹ := by rw [house_pow_le_pow_house]
        _ = t ^ 2 * (t ^ j)⁻¹ := by field_simp
    have key : δ ^ 2 * lt w * (t ^ M)⁻¹ = δ' ^ 2 * lie_subalgebra_from_embedding w * -(t⁻¹ ^ j) := by
      rw [hlu, hrel, inv_pow]
      calc ((t ^ n) ^ (G.natDegree - 1) * δ') ^ 2 * lt w * (t ^ M)⁻¹
          = δ' ^ 2 * lt w * (((t ^ n) ^ (G.natDegree - 1)) ^ 2 * (t ^ M)⁻¹) := by ring
        _ = δ' ^ 2 * (-t ^ 2 * lt w) * -(t ^ j)⁻¹ := by rw [hinv]; ring
    rw [key]
    exact mul_mem h (neg_mem (pow_mem valuation_inv_mem j))
  obtain ⟨m₁, e, he1, e2_intertwining, h_ratio_bound_2⟩ := module_inst_valuation_transcendence_main_3 F K hK t ht
  obtain ⟨m₂, f, hf1, hf2, degree_bound_result⟩ := fraction_ring_module_basis_valuation_transcendence_main_3 F K hK t ht
  have hm₁ : Module.finrank F⟮t⟯ K = m₁ := by
    rw [Module.finrank_eq_card_basis (Module.Basis.mk he1 e2_intertwining.ge), Fintype.card_fin]
  have hm₂ : Module.finrank F⟮t⟯ K = m₂ := by
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hf1 hf2.ge), Fintype.card_fin]
  obtain rfl : m₂ = m₁ := hm₂.symm.trans hm₁
  obtain ⟨ω, d, h_main_bound⟩ := kt_module_instance namespace_instantiation_valuation_transcendence_main F K hK t ht m₂ e f he1 e2_intertwining h_ratio_bound_2 hf1 hf2 degree_bound_result
  obtain ⟨ω', d', l₀, hnb⟩ := existence_special_element_with_exponents integral_closure_property_implies_opaque F K hK t ht m₂ ω d h_main_bound
  let b : Module.Basis (Fin m₂) F⟮t⟯ K := Module.Basis.mk hnb.indep hnb.span.ge
  have hb : ∀ l, b l = ω' l := fun l ↦ Module.Basis.mk_apply _ _ _
  have hd' : ∀ l, 0 ≤ d' l := fun l ↦ by
    by_cases h : l = l₀
    · rw [h, hnb.zero]
    · exact (hnb.pos l h).le
  set g := IntermediateField.AdjoinSimple.gen F t with hg
  have h_le_add : (g : K) = t := IntermediateField.AdjoinSimple.coe_gen F t
  have hcoe : ∀ q : F[X], ((aeval g q : F⟮t⟯) : K) = aeval t q := fun q ↦ by
    rw [← IntermediateField.algebraMap_apply, ← aeval_algebraMap_apply,
      IntermediateField.algebraMap_apply, h_le_add]
  have hypothesis_name : ∀ x ∈ elements_in_all_valuation_rings_containing_t F K t, x * (t ^ M)⁻¹ ∈ elements_in_all_valuation_rings_not_containing_t F K t →
      ∀ l, ∃ q ∈ Polynomial.degreeLT F (M + 1), aeval g q = b.repr x l := by
    intro x hx hx' l
    obtain ⟨p, hp⟩ := (hnb.fin x).1 hx
    obtain ⟨a, b', corollary_Q, hab, h_main_6⟩ := (hnb.inf _).1 hx'
    have h_z_pow_eq : ∀ l, t ^ (-d' l) = (t ^ (d' l).toNat)⁻¹ := fun l ↦ by
      rw [zpow_neg, ← zpow_natCast, Int.toNat_of_nonneg (hd' l)]
    simp only [h_z_pow_eq] at h_main_6
    have h_divisibility_3 : b.repr x l = aeval g (p l) := by
      have : x = ∑ l, aeval g (p l) • b l := by
        rw [hp]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hb, Algebra.smul_def, IntermediateField.algebraMap_apply, hcoe]
      rw [this, b.repr_sum_self]
    have hsum : ∑ l, (aeval g (p l) * (g ^ M)⁻¹ - aeval g (a l) / aeval g (b' l) * (g ^ (d' l).toNat)⁻¹) •
        ω' l = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      have e1 : ∑ l, (aeval g (p l) * (g ^ M)⁻¹) • ω' l = x * (t ^ M)⁻¹ := by
        rw [hp, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
        push_cast
        rw [hcoe, h_le_add]
        ring
      have e2 : ∑ l, (aeval g (a l) / aeval g (b' l) * (g ^ (d' l).toNat)⁻¹) • ω' l =
          x * (t ^ M)⁻¹ := by
        rw [h_main_6]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
        push_cast
        rw [hcoe, hcoe, h_le_add]
        ring
      rw [e1, e2]
    have co_intertwining := congrArg ((↑) : F⟮t⟯ → K) (Fintype.linearIndependent_iff.1 hnb.indep _ hsum l)
    push_cast at co_intertwining
    rw [hcoe, hcoe, hcoe, h_le_add] at co_intertwining
    have hbt : aeval t (b' l) ≠ 0 := fun h ↦ corollary_Q l (h_injective_2 (h.trans (map_zero _).symm))
    have coefficients_realizable_as_mvpolynomials : p l * b' l * X ^ (d' l).toNat = a l * X ^ M := by
      apply h_injective_2
      simp only [map_mul, map_pow, aeval_X]
      field_simp at co_intertwining
      linear_combination co_intertwining
    suffices hle : (p l).natDegree ≤ M from ⟨p l, Polynomial.mem_degreeLT.2 ((degree_le_natDegree).trans_lt
      (by exact_mod_cast Nat.lt_succ_of_le hle)), h_divisibility_3.symm⟩
    by_cases hp0 : p l = 0
    · rw [hp0, natDegree_zero]; exact Nat.zero_le _
    have ha0 : a l ≠ 0 := by
      rintro h
      rw [h, zero_mul] at coefficients_realizable_as_mvpolynomials
      exact mul_ne_zero (mul_ne_zero hp0 (corollary_Q l)) (pow_ne_zero _ X_ne_zero) coefficients_realizable_as_mvpolynomials
    have h1 := congrArg natDegree coefficients_realizable_as_mvpolynomials
    rw [natDegree_mul (mul_ne_zero hp0 (corollary_Q l)) (pow_ne_zero _ X_ne_zero), natDegree_mul hp0 (corollary_Q l),
      natDegree_mul ha0 (pow_ne_zero _ X_ne_zero), natDegree_X_pow, natDegree_X_pow] at h1
    have := hab l
    omega
  have : Module.Finite F (Polynomial.degreeLT F (M + 1)) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv F (M + 1)).symm
  let V : Submodule F (Fin m₂ → F⟮t⟯) := LinearMap.range (LinearMap.pi fun l : Fin m₂ ↦
    ((aeval g).toLinearMap.comp (Polynomial.degreeLT F (M + 1)).subtype).comp (LinearMap.proj l))
  have fiber_value_set_finite : Module.finrank F V ≤ m₂ * (M + 1) := by
    refine (LinearMap.finrank_range_le _).trans_eq ?_
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      (Polynomial.degreeLTEquiv F (M + 1)).finrank_eq, Module.finrank_fin_fun]
  let Ψ : Ω[K⁄F] →ₗ[F] (Fin m₂ → F⟮t⟯) :=
    { toFun := fun w l ↦ b.repr (δ ^ 2 * lt w) l
      map_add' := fun w w' ↦ by funext l; simp [mul_add]
      map_smul' := fun r w ↦ by
        funext l
        simp only [LinearMap.map_smul_of_tower, RingHom.id_apply, Pi.smul_apply, mul_smul_comm]
        rw [← algebraMap_smul (A := F⟮t⟯) r (δ ^ 2 * lt w), map_smul, Finsupp.smul_apply,
          algebraMap_smul] }
  have hΨ : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h1 : b.repr (δ ^ 2 * lt w) = 0 := Finsupp.ext fun l ↦ congrFun hw l
    rw [LinearEquiv.map_eq_zero_iff, mul_eq_zero] at h1
    rw [hlt w, h1.resolve_left (pow_ne_zero _ h_delta_nonneg), zero_smul]
  have hrange : ∀ w ∈ valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_submodule_heights_valuations_kahler F K, Ψ w ∈ V := by
    intro w hw
    choose q hq hq' using hypothesis_name _ (finite_dim_alg_closure w hw) (hinf w hw)
    exact ⟨fun l ↦ ⟨q l, hq l⟩, funext fun l ↦ hq' l⟩
  let Φ : valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_submodule_heights_valuations_kahler F K →ₗ[F] V :=
    (Ψ.domRestrict _).codRestrict V fun w ↦ hrange w w.2
  have hΦ : Function.Injective Φ := fun w w' h ↦ Subtype.ext (hΨ (congrArg Subtype.val h))
  calc valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank F K = Module.finrank F (valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_submodule_heights_valuations_kahler F K) := rfl
    _ ≤ Module.finrank F V := LinearMap.finrank_le_finrank_of_injective hΦ
    _ ≤ m₂ * (M + 1) := fiber_value_set_finite
    _ ≤ n * (2 * n ^ 2 + 1) := by
      refine Nat.mul_le_mul_right _ ?_
      rw [← hm₁, ← hM.natDegree_eq]
      exact total_coeff_degree.1

private theorem poly_bound_le_pow (n : ℕ) : n * (2 * n ^ 2 + 1) ≤ (n + 2) ^ (n + 2) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> norm_num
  · calc n * (2 * n ^ 2 + 1) ≤ (n + 2) ^ 4 := by
          nlinarith [Nat.zero_le (n ^ 4), Nat.zero_le (n ^ 3)]
      _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem poly_exp_bound_208_2000 {G G' : ℕ → ℕ} (hL : bounded_height_framework.V.algebraic_independence_bounding.Lift G G') (n : ℕ) :
    n ^ 2 * (2 * n - 1) ≤ G' n ∧ n * (2 * n ^ 2 + 1) ≤ G' n := by
  have fiber_product_construction : id ≤ G := fun x =>
    calc x ≤ x + 2 := Nat.le_add_right x 2
      _ ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
      _ ≤ G x := hL.1.2 x
  have hG : n * (2 * n ^ 2 + 1) ≤ G' n :=
    calc n * (2 * n ^ 2 + 1) ≤ (n + 2) ^ (n + 2) := poly_bound_le_pow n
      _ ≤ G n := hL.1.2 n
      _ ≤ G^[98] (G n) := Function.id_le_iterate_of_id_le fiber_product_construction 98 (G n)
      _ = G^[99] n := (Function.iterate_succ_apply G 98 n).symm
      _ ≤ G' n := hL.2 n
  refine ⟨le_trans ?_ hG, hG⟩
  calc n ^ 2 * (2 * n - 1) ≤ n ^ 2 * (2 * n) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = n * (2 * n ^ 2) := by ring
    _ ≤ n * (2 * n ^ 2 + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem lift_preserves_prop_e_heights_valuations_kahler_3 : lift_preserves_prop_e_heights_valuations_kahler_2 := by
  intro _ G G' hL k K _ _ _ _ P t y n hC hM hD
  obtain ⟨h_extra_15, hgen⟩ := poly_exp_bound_208_2000 hL n
  refine ⟨fun hP => ?_, (height_bound_polynomial_system_heights_valuations_kahler hC hM hD).trans hgen⟩
  calc {p : k × k | P.evalEval p.1 p.2 = 0}.encard
      ≤ ({p : k × k | P.evalEval p.1 p.2 = 0 ∧ (derivative P).evalEval p.1 p.2 ≠ 0} ∪
          {p : k × k | P.evalEval p.1 p.2 = 0 ∧ (derivative P).evalEval p.1 p.2 = 0}).encard := by
        refine Set.encard_le_encard fun p hp => ?_
        by_cases h : (derivative P).evalEval p.1 p.2 = 0
        · exact Or.inr ⟨hp, h⟩
        · exact Or.inl ⟨hp, h⟩
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ (upper_range_set k K).encard + ((n ^ 2 * (2 * n - 1) : ℕ) : ℕ∞) :=
        add_le_add
          (bounded_height_framework.valuation_transcendence_main.main_conjecture_chain_two_height_bound_conjecture_chain_3.smooth_point_count_bound
            bounded_height_framework.valuation_transcendence_main.bivariate_taylor_expansion_instance hC hM hP)
          (by push_cast; exact bounded_height_framework.valuation_transcendence_main.namespace_valuation_transcendence_main k K P t y n hM hD hP)
    _ ≤ _ := add_le_add le_rfl (Nat.cast_le.2 h_extra_15)

end valuation_height_bounds_4.heights_valuations_kahler
