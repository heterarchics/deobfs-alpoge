module
public import Proofs.poly_height_coefficient_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.bounded_integral_presentation
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding height_bounds_and_integral_closure

variable {E : alg_indep_data_algebraic_independence_bounding} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace auxiliary_polynomial_system_height_bound_transcendence
variable (M : auxiliary_polynomial_system_height_bound_transcendence g w)

attribute [local instance] alg_gen_w alg_fraction_ring_gen_w

def subalgebra_has_spanning_set (m : ℕ) (O : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w)) : Prop :=
  ∃ z : Fin m → gen w, Subalgebra.toSubmodule O = Submodule.span (MvPolynomial (Fin M.dim) ℚ) (Set.range z) ∧
    M.indep_data.good_tuple_structure_truncated_gauge_approximation m fun i => (z i : E.K)

theorem subalgebra_generator_transfer (G : ℕ → ℕ) (h_formally_smooth : integral_basis_extension G) {m : ℕ} (hm : main_estimates_and_descent m M.abbrev_polynomial_in_X)
    {O O' : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w)} (hO : M.subalgebra_has_spanning_set m O) (h_exists_13 : M.order ≤ O)
    (h_comap_bound : (O' : Set (gen w)) = coeff_submodule (divisor_set O (map (algebraMap ℤ ℚ) M.abbrev_polynomial_in_X))) :
    M.subalgebra_has_spanning_set (G m) O' := by
  obtain ⟨z, hz, weighted_monomial_function⟩ := hO
  let frame_weight_bounds_and_trilinear_estimates : Subring E.K := O.toSubring.map (gen w).val.toRingHom
  have h_open_cover : (frame_weight_bounds_and_trilinear_estimates : Set E.K) = Subtype.val '' (O : Set (gen w)) := Subring.coe_map _ _
  have h_deformation : (frame_weight_bounds_and_trilinear_estimates : Set E.K) = Submodule.span (adjoin_range_bounded_integral_presentation M.eval_basis) (Set.range fun i => (z i : E.K)) := by
    rw [h_open_cover, M.span_range_eq_image_of_span z, ← hz]
    rfl
  have hint : ∀ x ∈ gen (Sum.elim M.eval_basis fun i => (z i : E.K)), IsIntegral (adjoin_range_bounded_integral_presentation M.eval_basis) x →
      aeval (R := ℤ) M.eval_basis M.abbrev_polynomial_in_X * x ∈ frame_weight_bounds_and_trilinear_estimates := by
    intro x hx hxi
    have hle : gen (Sum.elim M.eval_basis fun i => (z i : E.K)) ≤ gen w := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨k | i, rfl⟩
      · rw [Sum.elim_inl, ← gen_eval_basis_coe_eq]; exact (M.gen_eval_basis k).2
      · exact (z i).2
    let xl : gen w := ⟨x, hle hx⟩
    have hmem : map (algebraMap ℤ ℚ) M.abbrev_polynomial_in_X • xl ∈ O := h_exists_13 (M.integral_element_times_resultant_in_order (M.isIntegral_of_coe (x := xl) hxi))
    rw [← SetLike.mem_coe, h_open_cover]
    refine ⟨_, hmem, ?_⟩
    rw [Algebra.smul_def, IntermediateField.coe_mul, algebraMap_gen_coe_eq_aeval, aeval_map_algebraMap]
  obtain ⟨z₁, hz1, hz'⟩ := h_formally_smooth M.indep_data m (fun i => (z i : E.K)) M.abbrev_polynomial_in_X frame_weight_bounds_and_trilinear_estimates weighted_monomial_function hm M.mordell_discriminant_nonzero h_deformation hint
  let z' : Fin (G m) → E.K := z₁
  have h_set_eq_singleton : (Submodule.span (adjoin_range_bounded_integral_presentation M.eval_basis) (Set.range z') : Set E.K) = Subtype.val '' (O' : Set (gen w)) := by
    rw [h_comap_bound, ← M.integral_closure_image_eq O M.abbrev_polynomial_in_X M.mordell_discriminant_nonzero]
    exact hz'
  have hex : ∀ i, ∃ y ∈ O', (y : E.K) = z' i := fun i => by
    have : z' i ∈ Submodule.span (adjoin_range_bounded_integral_presentation M.eval_basis) (Set.range z') := Submodule.subset_span (Set.mem_range_self i)
    rw [← SetLike.mem_coe, h_set_eq_singleton] at this
    exact this
  choose zeta_eval_triple h_eval_vanishes h_zeta_prop using hex
  have z_decomposition : (fun i => (zeta_eval_triple i : E.K)) = z' := funext h_zeta_prop
  refine ⟨zeta_eval_triple, ?_, z_decomposition ▸ (hz1 : M.indep_data.good_tuple_structure_truncated_gauge_approximation (G m) z')⟩
  apply SetLike.coe_injective
  apply Set.image_injective.mpr Subtype.val_injective
  rw [Subalgebra.coe_toSubmodule, ← h_set_eq_singleton, ← M.span_range_eq_image_of_span zeta_eval_triple, z_decomposition]

theorem order_has_spanning_set (G : ℕ → ℕ) (hR : size_bound_class.number_field_p_adic_transfer G) {m : ℕ} (hdim : M.dim ≤ m)
    (total_coeff_degree : M.minimal.natDegree ≤ m) (hsize : G (2 * g + 1) ≤ m) : M.subalgebra_has_spanning_set m M.order := by
  have hpos : 0 < M.power_basis.dim := M.power_basis.dim_pos
  have dim_formula : M.power_basis.dim ≤ m := M.power_basis_dim_eq_minimal_degree ▸ total_coeff_degree
  have h_deriv_degree_le : M.power_basis.dim ≤ g := M.power_basis_dim_eq_minimal_degree ▸ M.size.2.2.2.2.2.1.1
  let z : Fin m → gen w := fun i => M.power_basis.basis ⟨i % M.power_basis.dim, Nat.mod_lt _ hpos⟩
  refine ⟨z, ?_, ?_, ?_, fun i => ?_⟩
  · rw [order_to_submodule_eq_span_basis]
    congr 1
    apply Set.Subset.antisymm
    · rintro _ ⟨j, rfl⟩
      exact ⟨⟨j, by omega⟩, by simp only [z, Nat.mod_eq_of_lt j.2]⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, rfl⟩
  · show Fintype.card (Fin M.dim) ≤ m
    rw [Fintype.card_fin]; exact hdim
  · show Fintype.card (Fin m) ≤ m
    rw [Fintype.card_fin]
  · have hcoe : (z i : E.K) = M.eval_prim ^ (i % M.power_basis.dim) := by
      simp only [z, PowerBasis.coe_basis, power_basis_gen_eq_resultant_integral_basis, IntermediateField.coe_pow, gen_eval_prim_coe_eq]
    have hi : i % M.power_basis.dim ≤ 2 * g + 1 := by
      have := Nat.mod_lt (i : ℕ) hpos; omega
    have h := height_monotone_height_bounds_and_integral_closure hsize (M.filtration_power_membership G hR hi)
    rw [← hcoe] at h
    exact h

theorem total_degree_bound_resultant_integral_basis : (map (algebraMap ℤ ℚ) M.abbrev_polynomial_in_X).totalDegree ≤ 8 * g ^ 2 :=
  (Finset.sup_mono (support_map_subset _ _)).trans M.resultant_height_bound_resultant_integral_basis.1

theorem degree_subfield_le : adjoin_range_bounded_integral_presentation M.eval_basis ≤ adjoin_range_bounded_integral_presentation w := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨k, rfl⟩
  show M.eval_basis k ∈ Algebra.adjoin ℚ (Set.range w)
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨map (algebraMap ℤ ℚ) (M.base k), by
    show aeval w (map (algebraMap ℤ ℚ) (M.base k)) = M.eval_basis k
    rw [aeval_map_algebraMap]; rfl⟩

theorem integral_over_subfield_implies_ambient {x : E.K} (hx : IsIntegral (adjoin_range_bounded_integral_presentation M.eval_basis) x) :
    IsIntegral (adjoin_range_bounded_integral_presentation w) x := by
  simpa using IsIntegral.map_of_comp_eq (Subalgebra.inclusion M.degree_subfield_le).toRingHom (RingHom.id E.K)
    (RingHom.ext fun _ => rfl) hx

theorem elements_integral_over_subfield (l : ι) : IsIntegral (adjoin_range_bounded_integral_presentation M.eval_basis) (w l) := by
  have h1 : IsIntegral (adjoin_range_bounded_integral_presentation M.eval_basis) ((M.lead : E.K) * w l) := by
    refine ⟨(M.eqn l).map ((M.aeval_alg_equiv : MvPolynomial (Fin M.dim) ℚ →+* adjoin_range_bounded_integral_presentation M.eval_basis).comp
      (map (algebraMap ℤ ℚ))), (M.h_eqn_monic l).map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hc : (algebraMap (adjoin_range_bounded_integral_presentation M.eval_basis) E.K).comp ((M.aeval_alg_equiv : MvPolynomial (Fin M.dim) ℚ →+*
        adjoin_range_bounded_integral_presentation M.eval_basis).comp (map (algebraMap ℤ ℚ))) = (aeval (R := ℤ) M.eval_basis).toRingHom :=
      RingHom.ext fun p => by
        show ((M.aeval_alg_equiv (map (algebraMap ℤ ℚ) p) : adjoin_range_bounded_integral_presentation M.eval_basis) : E.K) = aeval M.eval_basis p
        rw [alg_equiv_coe_eq_aeval, aeval_map_algebraMap]
    rw [hc]
    have := (M.eval_mem_iff_zero (M.eqn l) _).mp (M.eval_in_ideal_2 l)
    simpa [nsmul_eq_mul] using this
  have h3 := (isIntegral_algebraMap (R := adjoin_range_bounded_integral_presentation M.eval_basis) (A := E.K)
    (x := algebraMap ℚ (adjoin_range_bounded_integral_presentation M.eval_basis) ((M.lead : ℚ)⁻¹))).mul h1
  have kernel_nonzero : (M.lead : E.K) ≠ 0 := by exact_mod_cast M.h_lead_pos.ne'
  have heq : algebraMap (adjoin_range_bounded_integral_presentation M.eval_basis) E.K (algebraMap ℚ (adjoin_range_bounded_integral_presentation M.eval_basis) ((M.lead : ℚ)⁻¹)) *
      ((M.lead : E.K) * w l) = w l := by
    rw [← IsScalarTower.algebraMap_apply, map_inv₀, map_natCast, ← mul_assoc, inv_mul_cancel₀ kernel_nonzero, one_mul]
  rwa [heq] at h3

theorem integral_over_ambient_implies_subfield {x : E.K} (hx : IsIntegral (adjoin_range_bounded_integral_presentation w) x) :
    IsIntegral (adjoin_range_bounded_integral_presentation M.eval_basis) x := by
  let T : Subalgebra (adjoin_range_bounded_integral_presentation M.eval_basis) E.K := Algebra.adjoin (adjoin_range_bounded_integral_presentation M.eval_basis) (Set.range w)
  have : Algebra.IsIntegral (adjoin_range_bounded_integral_presentation M.eval_basis) T :=
    Algebra.IsIntegral.adjoin (by rintro _ ⟨l, rfl⟩; exact M.elements_integral_over_subfield l)
  have hle : ∀ a ∈ adjoin_range_bounded_integral_presentation w, a ∈ T := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | algebraMap q =>
      rw [IsScalarTower.algebraMap_apply ℚ (adjoin_range_bounded_integral_presentation M.eval_basis) E.K]
      exact T.algebraMap_mem _
    | add x y _ _ hx hy => exact T.add_mem hx hy
    | mul x y _ _ hx hy => exact T.mul_mem hx hy
  let φ : adjoin_range_bounded_integral_presentation w →+* T :=
    { toFun := fun a => ⟨a, hle a a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  have h_prod_ne_zero : IsIntegral T x := IsIntegral.map_of_comp_eq φ (RingHom.id E.K) (RingHom.ext fun _ => rfl) hx
  exact isIntegral_trans x h_prod_ne_zero

end auxiliary_polynomial_system_height_bound_transcendence
end bounded_height_framework.bounded_integral_presentation
