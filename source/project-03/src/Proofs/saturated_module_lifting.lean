module
public import Proofs.bounded_kernel_lift_degree
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.bounded_integral_presentation
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding Fintype Matrix
open scoped Nat

theorem saturated_submodule_has_retraction {E : Type} [Fintype E] (S : Submodule ℤ (E → ℤ))
    (hS : ∀ (n : ℕ) (c : E → ℤ), n ≠ 0 → (n : ℤ) • c ∈ S → c ∈ S) :
    ∃ ρ : (E → ℤ) →ₗ[ℤ] (E → ℤ), (∀ c, ρ c ∈ S) ∧ ∀ c ∈ S, ρ c = c := by
  have : Module.IsTorsionFree ℤ ((E → ℤ) ⧸ S) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro r q hq
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective S q
    by_cases hr : r = 0
    · exact Or.inl hr
    right
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
    rw [Submodule.Quotient.mk_eq_zero]
    refine hS r.natAbs c (Int.natAbs_ne_zero.mpr hr) ?_
    rcases Int.natAbs_eq r with h | h
    · rwa [← h]
    · rw [h, neg_smul] at hq
      simpa using S.neg_mem hq
  obtain ⟨h, hh⟩ := Module.projective_lifting_property S.mkQ LinearMap.id S.mkQ_surjective
  refine ⟨LinearMap.id - h ∘ₗ S.mkQ, fun c => ?_, fun c hc => ?_⟩
  · have e := LinearMap.congr_fun hh (S.mkQ c)
    rw [← Submodule.Quotient.mk_eq_zero]
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq] at e
    simp only [LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.coe_comp, Function.comp_apply,
      Submodule.Quotient.mk_sub]
    rw [← Submodule.mkQ_apply S (h _), e, Submodule.mkQ_apply, sub_self]
  · have : S.mkQ c = 0 := (Submodule.Quotient.mk_eq_zero S).2 hc
    simp [this]

def saturation_submodule (D : ℕ) {σ μ ι : Type} [Fintype ι] (A : Matrix μ ι (MvPolynomial σ ℤ)) :
    Submodule ℤ (μ → MvPolynomial σ ℤ) where
  carrier := {w | ∃ (a : ℕ) (x : ι → MvPolynomial σ ℤ), A *ᵥ x = D ^ a • w}
  add_mem' := by
    rintro w₁ w₂ ⟨a₁, x₁, h₁⟩ ⟨a₂, x₂, h₂⟩
    refine ⟨a₁ + a₂, D ^ a₂ • x₁ + D ^ a₁ • x₂, ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h₁, h₂, smul_add, smul_smul, smul_smul,
      ← pow_add, ← pow_add, add_comm a₂ a₁]
  zero_mem' := ⟨0, 0, by simp⟩
  smul_mem' := by
    rintro c w ⟨a, x, h⟩
    exact ⟨a, c • x, by rw [Matrix.mulVec_smul, h, smul_comm]⟩

private def reconstruct_mv_polynomial_from_coeffs {σ μ : Type} (U : Finset (σ →₀ ℕ)) : (μ × U → ℤ) →ₗ[ℤ] (μ → MvPolynomial σ ℤ) where
  toFun c m := ∑ β : U, monomial (β : σ →₀ ℕ) (c (m, β))
  map_add' c d := by
    funext m
    simp [Finset.sum_add_distrib]
  map_smul' n c := by
    funext m
    simp [Finset.smul_sum, smul_monomial]

private theorem monomial_expansion_inverse {σ μ : Type} (U : Finset (σ →₀ ℕ)) (y : μ → MvPolynomial σ ℤ)
    (hy : ∀ m, (y m).support ⊆ U) : reconstruct_mv_polynomial_from_coeffs U (fun e => (y e.1).coeff e.2) = y := by
  funext m
  change ∑ β : U, monomial (β : σ →₀ ℕ) ((y m).coeff β) = y m
  rw [Finset.sum_coe_sort U (fun β => monomial β ((y m).coeff β))]
  conv_rhs => rw [(y m).as_sum]
  symm
  refine Finset.sum_subset (hy m) fun β _ hβ => ?_
  rw [notMem_support_iff.mp hβ, map_zero]

theorem ring_hom_commutes_with_matvec_bounded_integral_presentation {Λ : Type} [CommRing Λ] {σ μ ι : Type} [Fintype ι] (A : Matrix μ ι (MvPolynomial σ ℤ))
    (v : ι → MvPolynomial σ ℤ) : A.map (int_to_ring_map Λ) *ᵥ (int_to_ring_map Λ ∘ v) = int_to_ring_map Λ ∘ (A *ᵥ v) := by
  funext m
  exact (RingHom.map_mulVec _ _ _ _).symm

theorem ring_hom_preserves_linear_combination {Λ : Type} [CommRing Λ] {σ ι E : Type} [Fintype E] (d : ℕ)
    (p : ι → MvPolynomial σ ℤ) (c : E → ℤ) (V : E → ι → MvPolynomial σ ℤ) :
    int_to_ring_map Λ ∘ (d • p - ∑ e, c e • V e) = (d : Λ) • (int_to_ring_map Λ ∘ p) - ∑ e, (c e : Λ) • (int_to_ring_map Λ ∘ V e) := by
  funext i
  simp [Finset.sum_apply, map_sum, Nat.cast_smul_eq_nsmul, Int.cast_smul_eq_zsmul]

theorem fiberwise_solvable_lift {Λ : Type} [CommRing Λ] {σ μ ι κ : Type} [Fintype μ] [Fintype ι] [Fintype κ]
    (D : ℕ) (hD0 : D ≠ 0) (hD : IsUnit (D : Λ))
    (A : Matrix μ ι (MvPolynomial σ ℤ)) (B : Matrix ι κ (MvPolynomial σ ℤ))
    (existence_of_differentiable_determinant_function : ∀ v, A *ᵥ v = 0 → ∃ (a : ℕ) (z : κ → MvPolynomial σ ℤ), B *ᵥ z = D ^ a • v)
    (bound_helper : ∀ (n : ℕ) (w : μ → MvPolynomial σ ℤ), n ≠ 0 → (∃ x, A *ᵥ x = n • w) →
      ∃ (a : ℕ) (x : ι → MvPolynomial σ ℤ), A *ᵥ x = D ^ a • w)
    (x : ι → MvPolynomial σ Λ) (hx : A.map (int_to_ring_map Λ) *ᵥ x = 0) :
    ∃ z, B.map (int_to_ring_map Λ) *ᵥ z = x := by
  classical
  have hK : ∀ v, A *ᵥ v = 0 → ∃ z, B.map (int_to_ring_map Λ) *ᵥ z = int_to_ring_map Λ ∘ v := by
    intro v boolean_component_weight
    obtain ⟨a, z, hz⟩ := existence_of_differentiable_determinant_function v boolean_component_weight
    obtain ⟨u, hu⟩ := hD.pow a
    refine ⟨(↑u⁻¹ : Λ) • (int_to_ring_map Λ ∘ z), ?_⟩
    rw [Matrix.mulVec_smul, ring_hom_commutes_with_matvec_bounded_integral_presentation, hz]
    funext i
    simp only [Pi.smul_apply, Function.comp_apply, map_nsmul, ← Nat.cast_smul_eq_nsmul Λ, Nat.cast_pow, ← hu,
      smul_smul, Units.inv_mul, one_smul]
  set T : Finset (σ →₀ ℕ) := Finset.univ.biUnion fun i => (x i).support with hT
  let lam : ι × T → Λ := fun k => (x k.1).coeff k.2
  let S_k : ι × T → ι → MvPolynomial σ ℤ := fun k => Pi.single k.1 (monomial (k.2 : σ →₀ ℕ) 1)
  have h_x_sum_expansion : x = ∑ k, lam k • (int_to_ring_map Λ ∘ S_k k) := by
    funext i
    have hsub : (x i).support ⊆ T := Finset.subset_biUnion_of_mem (fun i => (x i).support) (Finset.mem_univ i)
    rw [Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Pi.smul_apply, Function.comp_apply, S_k, lam, Pi.single_apply, apply_ite (int_to_ring_map Λ), map_zero,
      smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, int_to_ring_map, map_monomial, map_one,
      smul_monomial, smul_eq_mul, mul_one]
    rw [Finset.sum_coe_sort T (fun β => monomial β ((x i).coeff β))]
    conv_lhs => rw [(x i).as_sum]
    exact Finset.sum_subset hsub fun β _ hβ => by rw [notMem_support_iff.mp hβ, map_zero]
  let y : ι × T → μ → MvPolynomial σ ℤ := fun k => A *ᵥ S_k k
  set U : Finset (σ →₀ ℕ) := Finset.univ.biUnion fun p : (ι × T) × μ => (y p.1 p.2).support with hU
  let cayley_transform_cayley_transform_exponential : ι × T → μ × U → ℤ := fun k e => (y k e.1).coeff e.2
  have hl_eq_weight_inv : ∀ k, reconstruct_mv_polynomial_from_coeffs U (cayley_transform_cayley_transform_exponential k) = y k := fun k =>
    monomial_expansion_inverse U (y k) fun m => Finset.subset_biUnion_of_mem (fun p : (ι × T) × μ => (y p.1 p.2).support)
      (Finset.mem_univ (k, m))
  have hAx : ∑ k, lam k • (int_to_ring_map Λ ∘ y k) = 0 := by
    rw [← hx, h_x_sum_expansion, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, ring_hom_commutes_with_matvec_bounded_integral_presentation]
  have hrel : ∀ e : μ × U, ∑ k, lam k * ((cayley_transform_cayley_transform_exponential k e : ℤ) : Λ) = 0 := by
    intro e
    have := congrArg (fun w => (w e.1).coeff e.2) hAx
    simpa [Finset.sum_apply, coeff_sum, cayley_transform_cayley_transform_exponential, int_to_ring_map, coeff_map] using this
  let S := (saturation_submodule D A).comap (reconstruct_mv_polynomial_from_coeffs U)
  have h_t_mem_invariant : ∀ (n : ℕ) (c : μ × U → ℤ), n ≠ 0 → (n : ℤ) • c ∈ S → c ∈ S := by
    intro n c hn hc
    obtain ⟨a, v, boolean_component_weight⟩ := hc
    rw [map_smul, natCast_zsmul, smul_smul] at boolean_component_weight
    exact bound_helper _ _ (mul_ne_zero (pow_ne_zero _ hD0) hn) ⟨v, boolean_component_weight⟩
  obtain ⟨ρ, has_retraction, h_retraction⟩ := saturated_submodule_has_retraction S h_t_mem_invariant
  let u : μ × U → μ → MvPolynomial σ ℤ := fun e => reconstruct_mv_polynomial_from_coeffs U (ρ fun j => if e = j then 1 else 0)
  have h_y_le_u_sq : ∀ k, A *ᵥ S_k k = ∑ e, cayley_transform_cayley_transform_exponential k e • u e := by
    intro k
    have hmem : cayley_transform_cayley_transform_exponential k ∈ S := ⟨0, S_k k, by rw [pow_zero, one_smul]; exact (hl_eq_weight_inv k).symm⟩
    have hsum : reconstruct_mv_polynomial_from_coeffs U (ρ (cayley_transform_cayley_transform_exponential k)) = ∑ e, cayley_transform_cayley_transform_exponential k e • u e := by
      conv_lhs => rw [pi_eq_sum_univ (cayley_transform_cayley_transform_exponential k)]
      rw [map_sum, map_sum]
      simp only [map_smul, u]
    change y k = _
    rw [← hsum, h_retraction _ hmem, hl_eq_weight_inv k]
  choose a v boolean_component_weight using fun e => has_retraction fun j => if e = j then (1 : ℤ) else 0
  set twisted_section := ∑ e, a e
  have hV : ∀ e, A *ᵥ (D ^ (twisted_section - a e) • v e) = D ^ twisted_section • u e := by
    intro e
    rw [Matrix.mulVec_smul, boolean_component_weight e, smul_smul, ← pow_add,
      Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e))]
  have hw : ∀ k, A *ᵥ (D ^ twisted_section • S_k k - ∑ e, cayley_transform_cayley_transform_exponential k e • (D ^ (twisted_section - a e) • v e)) = 0 := by
    intro k
    have he : ∀ e, A *ᵥ (cayley_transform_cayley_transform_exponential k e • (D ^ (twisted_section - a e) • v e)) = cayley_transform_cayley_transform_exponential k e • (D ^ twisted_section • u e) := fun e => by
      rw [Matrix.mulVec_smul, hV]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sum]
    simp_rw [he, h_y_le_u_sq k, Finset.smul_sum]
    simp_rw [smul_comm (D ^ twisted_section) (cayley_transform_cayley_transform_exponential k _)]
    exact sub_self _
  choose z hz using fun k => hK _ (hw k)
  have key : ∑ k, lam k • (int_to_ring_map Λ ∘ (D ^ twisted_section • S_k k - ∑ e, cayley_transform_cayley_transform_exponential k e • (D ^ (twisted_section - a e) • v e))) =
      ((D : Λ) ^ twisted_section) • x := by
    simp_rw [ring_hom_preserves_linear_combination, smul_sub, Finset.smul_sum, smul_smul]
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp_rw [← Finset.sum_smul, hrel, zero_smul, Finset.sum_const_zero, sub_zero]
    conv_rhs => rw [h_x_sum_expansion, Finset.smul_sum]
    simp_rw [smul_smul, Nat.cast_pow, mul_comm]
  obtain ⟨w, hw'⟩ := hD.pow twisted_section
  refine ⟨(↑w⁻¹ : Λ) • ∑ k, lam k • z k, ?_⟩
  rw [Matrix.mulVec_smul, Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul, hz]
  rw [key, ← hw', smul_smul, Units.inv_mul, one_smul]

theorem choice_admissibility.mono {g g' : ℕ} {σ μ ι : Type} [Fintype σ] [Fintype μ] [Fintype ι]
    {B : Matrix μ ι (MvPolynomial σ ℤ)} (h : choice_admissibility g B) (hg : g ≤ g') : choice_admissibility g' B :=
  ⟨h.1.trans hg, fun m i => ⟨(h.2 m i).1.trans hg, (h.2 m i).2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩⟩

theorem common_denominator_finite_family {σ : Type} (p : MvPolynomial σ ℚ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ q : MvPolynomial σ ℤ, int_to_ring_map ℚ q = n • p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s r =>
    refine ⟨r.den, r.den_ne_zero, monomial s r.num, ?_⟩
    rw [int_to_ring_map, map_monomial, smul_monomial, nsmul_eq_mul, eq_intCast, mul_comm, Rat.mul_den_eq_num]
  | add p q hp hq =>
    obtain ⟨n, hn, p', hp'⟩ := hp
    obtain ⟨m, hm, q', hq'⟩ := hq
    refine ⟨n * m, mul_ne_zero hn hm, m • p' + n • q', ?_⟩
    rw [map_add, map_nsmul, map_nsmul, hp', hq', smul_add, smul_smul, smul_smul, mul_comm m n]

theorem rational_vector_clear_denominator {σ κ : Type} [Fintype κ] (p : κ → MvPolynomial σ ℚ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ q : κ → MvPolynomial σ ℤ, int_to_ring_map ℚ ∘ q = n • p := by
  classical
  choose n hn q hq using fun j => common_denominator_finite_family (p j)
  refine ⟨∏ j, n j, Finset.prod_ne_zero_iff.mpr fun j _ => hn j,
    fun j => (∏ j' ∈ Finset.univ.erase j, n j') • q j, ?_⟩
  funext j
  simp only [Function.comp_apply, Pi.smul_apply, map_nsmul, hq, smul_smul]
  rw [Finset.prod_erase_mul _ _ (Finset.mem_univ j)]

theorem lift_preserves_opaque_property_bounded_integral_presentation_2 : lift_preserves_field_and_opaque_to := by
  intro G G' hL hF hT g σ μ ι _ _ _ A hA
  obtain ⟨m, B, hB, hAB, hBf⟩ := hF g σ μ ι A hA
  have h1 : G g ≤ G' g := hL.le (i := 1) (by simp) (by norm_num)
  have h2 : G (G g) ≤ G' g := hL.le (i := 2) le_rfl (by norm_num)
  refine ⟨m, B, hB.mono h1, hAB, fun Λ _ _ hU x hx => ?_⟩
  refine fiberwise_solvable_lift (G' g)! (Nat.factorial_ne_zero _) hU A B ?_ ?_ x hx
  · intro v boolean_component_weight
    have hq : A.map (int_to_ring_map ℚ) *ᵥ (int_to_ring_map ℚ ∘ v) = 0 := by
      rw [ring_hom_commutes_with_matvec_bounded_integral_presentation, boolean_component_weight]
      funext i
      simp
    obtain ⟨int_matrix_to_rat_bilinear_form_shift_operator, h_witness_80⟩ := hBf ℚ (Field.toIsField ℚ)
      (Ne.isUnit (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) _ hq
    obtain ⟨n, hn, z', hz'⟩ := rational_vector_clear_denominator int_matrix_to_rat_bilinear_form_shift_operator
    have hinj : Function.Injective (int_to_ring_map ℚ : MvPolynomial σ ℤ → MvPolynomial σ ℚ) :=
      MvPolynomial.map_injective _ Int.cast_injective
    have h_fiber_eq : B *ᵥ z' = n • v := by
      have h := ring_hom_commutes_with_matvec_bounded_integral_presentation (Λ := ℚ) B z'
      rw [hz', Matrix.mulVec_smul, h_witness_80] at h
      funext i
      apply hinj
      have := congrFun h i
      simp only [Pi.smul_apply, Function.comp_apply] at this
      rw [← this, Pi.smul_apply, map_nsmul]
    obtain ⟨a, z, hz⟩ := hT (G g) σ ι (Fin m) B hB n v hn ⟨z', h_fiber_eq⟩
    obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h2
    exact ⟨a, c ^ a • z, by rw [Matrix.mulVec_smul, hz, smul_smul, hc, mul_pow, mul_comm]⟩
  · intro n w hn hex
    obtain ⟨a, y, hy⟩ := hT g σ μ ι A hA n w hn hex
    obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h1
    exact ⟨a, c ^ a • y, by rw [Matrix.mulVec_smul, hy, smul_smul, hc, mul_pow, mul_comm]⟩

end bounded_height_framework.bounded_integral_presentation
