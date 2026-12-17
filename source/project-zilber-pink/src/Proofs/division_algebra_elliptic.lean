import Mathlib
import Proofs.division_algebra_height_chain
import Proofs.period_pair_lattice_2
import Proofs.elliptic_torsion_bound_2
import Proofs.galois_conjugation_frame
import Proofs.frame_invariants_nonzero
import Proofs.namespace_membership

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.division_algebra_existence_2

open Polynomial WeierstrassCurve.Affine elliptic_torsion_conjecture.F elliptic_torsion_conjecture.F.galois_conjugation_frame_maps

noncomputable section

section section_name_107

variable {K : Type} [Field K] [CharZero K]

local notation "positive_valuation_set" => AlgebraicClosure K

theorem frame_exists_for_lambda (W : WeierstrassCurve K) [W.IsElliptic] (l : positive_valuation_set) (hl : isomorphic_over_algebraic_closure W l) :
    ∃ fr : Frame W, fr.lam = l := by
  obtain ⟨transfer_structure_embedding_tower_proportionality, h_proportionality⟩ := hl
  have etale_lifting_3 := congrArg WeierstrassCurve.b₂ h_proportionality
  have integrality_adjoint_kernel := congrArg WeierstrassCurve.b₄ h_proportionality
  have h_dual_bound := congrArg WeierstrassCurve.b₆ h_proportionality
  have hD := congrArg WeierstrassCurve.Δ h_proportionality
  rw [WeierstrassCurve.variableChange_b₂,
    show (W.baseChange positive_valuation_set).b₂ = algebraMap K positive_valuation_set W.b₂ from WeierstrassCurve.map_b₂ ..,
    show (augmented_label l).b₂ = -4 * (1 + l) by simp [WeierstrassCurve.b₂, augmented_label, a_le_t_minus_invR_times_J_t_eq_one]; ring] at etale_lifting_3
  rw [WeierstrassCurve.variableChange_b₄,
    show (W.baseChange positive_valuation_set).b₂ = algebraMap K positive_valuation_set W.b₂ from WeierstrassCurve.map_b₂ ..,
    show (W.baseChange positive_valuation_set).b₄ = algebraMap K positive_valuation_set W.b₄ from WeierstrassCurve.map_b₄ ..,
    show (augmented_label l).b₄ = 2 * l by simp [WeierstrassCurve.b₄, augmented_label, a_le_t_minus_invR_times_J_t_eq_one]] at integrality_adjoint_kernel
  rw [WeierstrassCurve.variableChange_b₆,
    show (W.baseChange positive_valuation_set).b₂ = algebraMap K positive_valuation_set W.b₂ from WeierstrassCurve.map_b₂ ..,
    show (W.baseChange positive_valuation_set).b₄ = algebraMap K positive_valuation_set W.b₄ from WeierstrassCurve.map_b₄ ..,
    show (W.baseChange positive_valuation_set).b₆ = algebraMap K positive_valuation_set W.b₆ from WeierstrassCurve.map_b₆ ..,
    show (augmented_label l).b₆ = 0 by simp [WeierstrassCurve.b₆, augmented_label, a_le_t_minus_invR_times_J_t_eq_one]] at h_dual_bound
  rw [WeierstrassCurve.variableChange_Δ,
    show (W.baseChange positive_valuation_set).Δ = algebraMap K positive_valuation_set W.Δ from WeierstrassCurve.map_Δ ..,
    show (augmented_label l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 by
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈, augmented_label, a_le_t_minus_invR_times_J_t_eq_one]; ring] at hD
  rw [Units.val_inv_eq_inv_val] at etale_lifting_3 integrality_adjoint_kernel h_dual_bound hD
  have hu : (transfer_structure_embedding_tower_proportionality.u : positive_valuation_set) ≠ 0 := Units.ne_zero _
  have hb2 : algebraMap K positive_valuation_set W.b₂ = -4 * (1 + l) * (transfer_structure_embedding_tower_proportionality.u : positive_valuation_set) ^ 2 - 12 * transfer_structure_embedding_tower_proportionality.r := by
    field_simp at etale_lifting_3; linear_combination etale_lifting_3
  have h_vanishing_lift : algebraMap K positive_valuation_set W.b₄ =
      2 * l * (transfer_structure_embedding_tower_proportionality.u : positive_valuation_set) ^ 4 - transfer_structure_embedding_tower_proportionality.r * algebraMap K positive_valuation_set W.b₂ - 6 * transfer_structure_embedding_tower_proportionality.r ^ 2 := by
    field_simp at integrality_adjoint_kernel; linear_combination integrality_adjoint_kernel
  have h_last_component_21 : algebraMap K positive_valuation_set W.b₆ = -(2 * transfer_structure_embedding_tower_proportionality.r * algebraMap K positive_valuation_set W.b₄) -
      transfer_structure_embedding_tower_proportionality.r ^ 2 * algebraMap K positive_valuation_set W.b₂ - 4 * transfer_structure_embedding_tower_proportionality.r ^ 3 := by
    field_simp at h_dual_bound; linear_combination h_dual_bound
  have algebra_map_delta_ne_zero : algebraMap K positive_valuation_set W.Δ ≠ 0 :=
    (map_ne_zero (algebraMap K positive_valuation_set)).mpr W.isUnit_Δ.ne_zero
  have h_d_nonempty : 16 * l ^ 2 * (l - 1) ^ 2 ≠ 0 := by
    rw [← hD]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hu)) algebra_map_delta_ne_zero
  have h_last_bound_4 : l ≠ 0 := fun h => h_d_nonempty (by rw [h]; ring)
  have l_ne_one : l - 1 ≠ 0 := fun h => h_d_nonempty (by rw [h]; ring)
  have hu2 : (transfer_structure_embedding_tower_proportionality.u : positive_valuation_set) ^ 2 ≠ 0 := pow_ne_zero _ hu
  have height_zero_one_bound_2 : transfer_structure_embedding_tower_proportionality.r ≠ transfer_structure_embedding_tower_proportionality.r + (transfer_structure_embedding_tower_proportionality.u : positive_valuation_set) ^ 2 := fun h => hu2 (by linear_combination -h)
  have h_height_bound_25 : transfer_structure_embedding_tower_proportionality.r ≠ transfer_structure_embedding_tower_proportionality.r + (transfer_structure_embedding_tower_proportionality.u : positive_valuation_set) ^ 2 * l :=
    fun h => mul_ne_zero hu2 h_last_bound_4 (by linear_combination -h)
  have h12 : transfer_structure_embedding_tower_proportionality.r + (transfer_structure_embedding_tower_proportionality.u : positive_valuation_set) ^ 2 ≠ transfer_structure_embedding_tower_proportionality.r + (transfer_structure_embedding_tower_proportionality.u : positive_valuation_set) ^ 2 * l :=
    fun h => mul_ne_zero hu2 l_ne_one (by linear_combination -h)
  refine ⟨⟨![transfer_structure_embedding_tower_proportionality.r, transfer_structure_embedding_tower_proportionality.r + (transfer_structure_embedding_tower_proportionality.u : positive_valuation_set) ^ 2, transfer_structure_embedding_tower_proportionality.r + (transfer_structure_embedding_tower_proportionality.u : positive_valuation_set) ^ 2 * l], (transfer_structure_embedding_tower_proportionality.u : positive_valuation_set), ?_, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> simp [WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly, map_ofNat]
    · linear_combination h_last_component_21 + 2 * (transfer_structure_embedding_tower_proportionality.r - transfer_structure_embedding_tower_proportionality.r) * h_vanishing_lift + (transfer_structure_embedding_tower_proportionality.r - transfer_structure_embedding_tower_proportionality.r) ^ 2 * hb2
    · linear_combination h_last_component_21 + 2 * (transfer_structure_embedding_tower_proportionality.u : positive_valuation_set) ^ 2 * h_vanishing_lift + ((transfer_structure_embedding_tower_proportionality.u : positive_valuation_set) ^ 2) ^ 2 * hb2
    · linear_combination h_last_component_21 + 2 * ((transfer_structure_embedding_tower_proportionality.u : positive_valuation_set) ^ 2 * l) * h_vanishing_lift + ((transfer_structure_embedding_tower_proportionality.u : positive_valuation_set) ^ 2 * l) ^ 2 * hb2
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;>
      first | exact h_last_bound_4 h | exact h_last_bound_4 h.symm | exact l_ne_one (sub_eq_zero.mpr h)
  · simp
  · simp [Frame.lam]

end section_name_107

theorem root_set_adjoin_degree_bound {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E]
    [IsAlgClosed E] (p : F[X]) (hp : p.natDegree ≤ 3) :
    Module.finrank F (IntermediateField.adjoin F (p.rootSet E)) ≤ 6 := by
  have hsplit : (p.map (algebraMap F E)).Splits := IsAlgClosed.splits _
  have : Fact (p.map (algebraMap F E)).Splits := ⟨hsplit⟩
  have : p.IsSplittingField F (IntermediateField.adjoin F (p.rootSet E)) :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : Normal F p.SplittingField := Normal.of_isSplittingField p
  have : IsGalois F p.SplittingField := {}
  have h1 : Nat.card p.Gal = Module.finrank F p.SplittingField := IsGalois.card_aut_eq_finrank F _
  have h2 : Module.finrank F (IntermediateField.adjoin F (p.rootSet E)) =
      Module.finrank F p.SplittingField :=
    (IsSplittingField.algEquiv (IntermediateField.adjoin F (p.rootSet E)) p).toLinearEquiv.finrank_eq
  have h3 : Nat.card p.Gal ≤ Nat.card (Equiv.Perm (p.rootSet E)) :=
    Nat.card_le_card_of_injective _ (Gal.galActionHom_injective p E)
  have h4 : Nat.card (p.rootSet E) ≤ 3 := by
    rw [Nat.card_coe_set_eq]
    exact (Polynomial.ncard_rootSet_le _ _).trans hp
  have h5 : Nat.card (Equiv.Perm (p.rootSet E)) ≤ 6 := by
    rw [Nat.card_perm]
    exact (Nat.factorial_le h4).trans (by decide)
  omega

section Main

variable {K : Type} [Field K] [NumberField K]

local notation "positive_valuation_set" => AlgebraicClosure K

theorem frame_is_additive_division_algebra_existence : frame_is_additive_galois_conjugation_frame_maps := fun K _ _ W _ fr => (elliptic_torsion_conjecture.C.frame_nonsingular_additive_bijective_torsion_valuation_bounds_3 K W fr).2.1

theorem galois_invariant_in_base_field {W : WeierstrassCurve K} (fr : Frame W) (x : positive_valuation_set)
    (h : ∀ σ : positive_valuation_set ≃ₐ[K] positive_valuation_set, (∀ i, σ (fr.e i) = fr.e i) → σ x = x) : x ∈ peirce_condition W := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (peirce_condition W), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  exact h σ (fun j => hσ _ (fr.e_image_in_sigma_algebra j))

theorem galois_invariant_sum_division_algebra_existence {W : WeierstrassCurve K} [W.IsElliptic] {N : ℕ} {T : triplet_structure W} (hS : torsion_valuation_setup W N T)
    (fr : Frame W) (σ : positive_valuation_set ≃ₐ[K] positive_valuation_set) (he : ∀ i, σ (fr.e i) = fr.e i) (p : positive_valuation_set[X])
    (hp : p.map (σ : positive_valuation_set →+* positive_valuation_set) = p) :
    σ (∑ᶠ Q ∈ nonzero_points_set fr.lam (fr.differential_matrix_data N T N), p.eval (witt_index_inr_inr_inr_inl Q)) =
      ∑ᶠ Q ∈ nonzero_points_set fr.lam (fr.differential_matrix_data N T N), p.eval (witt_index_inr_inr_inr_inl Q) := by
  have hfin := torsion_poly_coeff_fixed_by_aut frame_is_additive_division_algebra_existence hS fr (dvd_refl N)
  have e1 := AddEquiv.map_finsum_mem (σ : positive_valuation_set ≃+* positive_valuation_set).toAddEquiv (fun Q => p.eval (witt_index_inr_inr_inr_inl Q)) hfin
  refine Eq.trans e1 ?_
  apply finsum_mem_eq_of_bijOn (conj σ (frame_lambda_fixed_by_galois fr σ he)) (torsion_level_set_finite frame_is_additive_division_algebra_existence hS fr N σ he)
  intro Q _
  rw [conj_commutes_with_coordinate]
  have e2 : (σ : positive_valuation_set →+* positive_valuation_set) (p.eval (witt_index_inr_inr_inr_inl Q)) = (p.map (σ : positive_valuation_set →+* positive_valuation_set)).eval ((σ : positive_valuation_set →+* positive_valuation_set) (witt_index_inr_inr_inr_inl Q)) := by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  rw [hp] at e2
  exact e2

theorem division_algebra_existence_main2 : elliptic_torsion_conjecture.weierstrass_period_bounds.division_algebra_main_chain.division_algebra_existence := by
  intro K _ _ W _ N l h_witness_6 hst hN
  obtain ⟨T, hT, threshold_2⟩ := hst
  have hS : torsion_valuation_setup W N T := ⟨hN, hT, threshold_2⟩
  obtain ⟨fr, rfl⟩ := frame_exists_for_lambda W l h_witness_6
  have h_injective_20 : Function.Injective (AddMonoidHom.mk' fr.scaled_y0 (frame_is_additive_division_algebra_existence K W fr)) :=
    (elliptic_torsion_conjecture.C.frame_nonsingular_additive_bijective_torsion_valuation_bounds_3 K W fr).2.2.1
  have h_tower_bound : addOrderOf (fr.scaled_y0 T) = N := by
    rw [← hT]; exact addOrderOf_injective (AddMonoidHom.mk' fr.scaled_y0 (frame_is_additive_division_algebra_existence K W fr)) h_injective_20 T
  have hc_le_n : fr.differential_matrix_data N T N = AddSubgroup.zmultiples (fr.scaled_y0 T) := by
    simp [Frame.differential_matrix_data, Nat.div_self (by omega : 0 < N)]
  have h_map_eval_commute : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, σ fr.lam = fr.lam →
      (f fr.lam).map (σ : AlgebraicClosure K →+* AlgebraicClosure K) = f fr.lam := by
    intro σ hl; simp [f, hl]
  have main_hypothesis_bundle_instance : sum_deriv_f_eval fr.lam (fr.differential_matrix_data N T N) ∈ peirce_condition W := by
    apply galois_invariant_in_base_field fr
    intro σ he
    exact galois_invariant_sum_division_algebra_existence hS fr σ he _ (by rw [← Polynomial.derivative_map, h_map_eval_commute σ (frame_lambda_fixed_by_galois fr σ he)])
  have height_of_pair_u_one : auxiliary_main fr.lam (fr.differential_matrix_data N T N) ∈ peirce_condition W := by
    have e : auxiliary_main fr.lam (fr.differential_matrix_data N T N) = ∑ᶠ Q ∈ nonzero_points_set fr.lam (fr.differential_matrix_data N T N),
        (C 2 * f fr.lam + X * derivative (f fr.lam)).eval (witt_index_inr_inr_inr_inl Q) := by
      unfold auxiliary_main; apply finsum_mem_congr rfl; intro Q _; simp
    rw [e]
    apply galois_invariant_in_base_field fr
    intro σ he
    exact galois_invariant_sum_division_algebra_existence hS fr σ he _ (by
      simp [Polynomial.map_add, Polynomial.map_mul, ← Polynomial.derivative_map,
        h_map_eval_commute σ (frame_lambda_fixed_by_galois fr σ he), map_ofNat])

  set C0 := fr.differential_matrix_data N T N with valuation_compat_2
  have hl : fr.lam ∈ peirce_condition W := fr.frame_lambda_in_torsion_field.2
  have logHeight_nat_bound : ∀ n : ℕ, ((n : AlgebraicClosure K)) ∈ peirce_condition W := fun n => natCast_mem (peirce_condition W) n
  have h4 : (4 : AlgebraicClosure K) ∈ peirce_condition W := by exact_mod_cast logHeight_nat_bound 4
  have h5 : (5 : AlgebraicClosure K) ∈ peirce_condition W := by exact_mod_cast logHeight_nat_bound 5
  have h7 : (7 : AlgebraicClosure K) ∈ peirce_condition W := by exact_mod_cast logHeight_nat_bound 7
  have norm_inv_two_complex_le_one : a_le_t_minus_invR_times_J_t_eq_one fr.lam ∈ peirce_condition W := by unfold a_le_t_minus_invR_times_J_t_eq_one; exact neg_mem (add_mem (one_mem _) hl)
  have hc1 : fr.lam - 5 * sum_deriv_f_eval fr.lam C0 ∈ peirce_condition W := sub_mem hl (mul_mem h5 main_hypothesis_bundle_instance)
  have hc0 : -4 * a_le_t_minus_invR_times_J_t_eq_one fr.lam * sum_deriv_f_eval fr.lam C0 - 7 * auxiliary_main fr.lam C0 ∈ peirce_condition W :=
    sub_mem (mul_mem (mul_mem (neg_mem h4) norm_inv_two_complex_le_one) main_hypothesis_bundle_instance) (mul_mem h7 height_of_pair_u_one)
  let unit_inverse_in_group : (peirce_condition W)[X] := X ^ 3 + C (⟨a_le_t_minus_invR_times_J_t_eq_one fr.lam, norm_inv_two_complex_le_one⟩ : peirce_condition W) * X ^ 2 +
    C (⟨fr.lam - 5 * sum_deriv_f_eval fr.lam C0, hc1⟩ : peirce_condition W) * X + C (⟨_, hc0⟩ : peirce_condition W)
  have h_le_add : unit_inverse_in_group.map (algebraMap (peirce_condition W) (AlgebraicClosure K)) = g fr.lam C0 := by
    simp [unit_inverse_in_group, g]
  have unit_inv_nat_degree : unit_inverse_in_group.natDegree = 3 := by simp only [unit_inverse_in_group]; compute_degree!
  have h_monic_3 : unit_inverse_in_group.Monic := by simp only [unit_inverse_in_group]; monicity!
  have g_fact_nonneg : unit_inverse_in_group ≠ 0 := h_monic_3.ne_zero
  set P := g fr.lam C0 with h_p_def_2
  have h_monic_7 : P.Monic := by rw [← h_le_add]; exact h_monic_3.map _
  have hPdeg : P.natDegree = 3 := by rw [← h_le_add, Polynomial.natDegree_map, unit_inv_nat_degree]
  have h_splits : P.Splits := IsAlgClosed.splits _
  have hcard : P.roots.card = 3 := by rw [splits_iff_card_roots.mp h_splits, hPdeg]
  obtain ⟨a, b, c, habc⟩ := Multiset.card_eq_three.mp hcard
  have hP : P = (X - C a) * ((X - C b) * (X - C c)) := by
    rw [Splits.eq_prod_roots_of_monic h_splits h_monic_7, habc]
    simp

  let K1 : IntermediateField (peirce_condition W) (AlgebraicClosure K) := IntermediateField.adjoin (peirce_condition W) (unit_inverse_in_group.rootSet (AlgebraicClosure K))
  have bounded_integral_power_and_root : ∀ x : AlgebraicClosure K, P.eval x = 0 → x ∈ K1 := by
    intro x hx
    apply IntermediateField.subset_adjoin
    rw [Polynomial.mem_rootSet]
    refine ⟨g_fact_nonneg, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, h_le_add]
    exact hx
  have ha : a ∈ K1 := bounded_integral_power_and_root a (by rw [hP]; simp)
  have hb : b ∈ K1 := bounded_integral_power_and_root b (by rw [hP]; simp)
  have hc : c ∈ K1 := bounded_integral_power_and_root c (by rw [hP]; simp)
  have lam_in_k1 : fr.lam ∈ K1 := IntermediateField.algebraMap_mem K1 (⟨fr.lam, hl⟩ : peirce_condition W)
  have hfd : FiniteDimensional (peirce_condition W) K1 := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    obtain ⟨h0, h1⟩ := Polynomial.mem_rootSet.mp hx
    exact (IsAlgebraic.isIntegral ⟨unit_inverse_in_group, h0, h1⟩)
  have finite_dim_k1 : FiniteDimensional ℚ K1 := Module.Finite.trans (peirce_condition W) K1
  have hNF : NumberField K1 :=
    { to_charZero := charZero_of_injective_algebraMap (algebraMap (peirce_condition W) K1).injective
      to_finiteDimensional := finite_dim_k1 }
  have total_coeff_degree : Module.finrank ℚ K1 ≤ 36 * Module.finrank ℚ K := by
    have h1 := Module.finrank_mul_finrank ℚ (peirce_condition W) K1
    have h2 := elliptic_torsion_conjecture.F.weierstrass_torsion_bound_restated K W
    have h3 := root_set_adjoin_degree_bound (E := AlgebraicClosure K) unit_inverse_in_group (le_of_eq unit_inv_nat_degree)
    rw [← h1]
    calc Module.finrank ℚ (peirce_condition W) * Module.finrank (peirce_condition W) K1 ≤ (6 * Module.finrank ℚ K) * 6 :=
          Nat.mul_le_mul h2 h3
      _ = 36 * Module.finrank ℚ K := by ring
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  let ι : AlgebraicClosure K →+* ℂ :=
    (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure K)).toRingHom
  obtain ⟨m, hm_bound, hm⟩ := elliptic_torsion_conjecture.C.trivial_namespace_membership (AlgebraicClosure K) ℂ ι fr.lam
  have h_nonzero_finite : Finite C0 := by
    rw [hc_le_n]
    have hfo : IsOfFinAddOrder (fr.scaled_y0 T) := addOrderOf_pos_iff.mp (by omega)
    exact hfo.finite_zmultiples
  obtain ⟨_, _, _, _, h_ring_hom_inv⟩ := elliptic_torsion_conjecture.F.ring_hom_preserves_extended_invariants_restated (AlgebraicClosure K) ℂ ι fr.lam m hm C0
  have is_unit_preserved_under_ring_map : C0.map m = AddSubgroup.zmultiples (m (fr.scaled_y0 T)) := by
    rw [hc_le_n, AddMonoidHom.map_zmultiples]
  have embed_pair_order : addOrderOf (m (fr.scaled_y0 T)) = N := by
    rw [addOrderOf_injective m hm_bound, h_tower_bound]
  have is_homogeneous_2 := elliptic_torsion_conjecture.C.frame_lambda_not_zero_or_one_torsion_valuation_bounds_3 K W fr
  have h_last_bound_4 : ι fr.lam ≠ 0 := (map_ne_zero ι).mpr is_homogeneous_2.1
  have l_ne_one : ι fr.lam ≠ 1 := fun h => is_homogeneous_2.2 (ι.injective (h.trans (map_one ι).symm))
  obtain ⟨Λ, division_alg_witness, torsion_lattice_witness⟩ := torsion_point_lattice_existence (ι fr.lam) h_last_bound_4 l_ne_one (m (fr.scaled_y0 T)) N hN embed_pair_order
  refine ⟨ι, Λ, division_alg_witness, K1, inferInstance, hNF, ι.comp (algebraMap K1 (AlgebraicClosure K)),
    ⟨fr.lam, lam_in_k1⟩, ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩], rfl, ?_, total_coeff_degree⟩
  rw [torsion_lattice_witness, ← is_unit_preserved_under_ring_map, h_ring_hom_inv, ← h_p_def_2, hP]
  simp [Fin.prod_univ_three, Polynomial.map_mul, mul_assoc]

end Main

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.division_algebra_existence_2

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

theorem division_algebra_existence_main3 : elliptic_torsion_conjecture.weierstrass_period_bounds.division_algebra_main_chain.division_algebra_existence := division_algebra_existence_2.division_algebra_existence_main2

end elliptic_torsion_conjecture.weierstrass_period_bounds
