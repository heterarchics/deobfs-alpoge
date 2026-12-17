module
public import Proofs.dual_valuation_props
public import Proofs.fractional_ideal_automorphism
public import Proofs.galois_descent_automorphism
public import Proofs.automorphism_extension_lift
public import Proofs.tensor_product_alg_hom
public import Proofs.ring_equiv_subalgebra_comap
public import Proofs.transcendence_basis_module
public import Proofs.witt_filtration_compat
public import Proofs.transcendence_degree_transfer
public import Proofs.tensor_lift_injectivity
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual.dual_pairing_specialization

open Module NumberField

section subalgebra_extension_existence

variable {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ}

theorem dual_map_scalar_mul (u φ : F) (x : Fin g → F) : eval_2 L (u * φ) x = u • eval_2 L φ x := mul_smul _ _ _

theorem witness_nonzero [CharZero L] (hB : dual_kaehler_jacobian_transcendence) {φ : F} {x : Fin g → F} (hx : AlgebraicIndependent L x)
    (hφ : φ ≠ 0) : eval_2 L φ x ≠ 0 := by
  rw [← mul_one φ, dual_map_scalar_mul]
  exact smul_ne_zero hφ ((hB L F g x).2.1.1 hx)

end subalgebra_extension_existence

variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra dual_algebraic_closure_Q F]
  {a : L →+* dual_algebraic_closure_Q} {ψ : K →+* F} {g : ℕ}

theorem lifting_through_field_map (hc : proper_flat_pullback_cover_structure a ψ) {h : K} {c : dual_algebraic_closure_Q} (e : ψ h = algebraMap dual_algebraic_closure_Q F c) :
    ∃ l : L, algebraMap L K l = h := by
  obtain ⟨-, lin, -⟩ := hc
  have linear_combination_smooth_order_3 (x : Fin 2 → K) (hx : ∀ s t : L, algebraMap L K s * x 0 + algebraMap L K t * x 1 = 0 → s = 0 ∧ t = 0)
      (s t : dual_algebraic_closure_Q) (hst : algebraMap dual_algebraic_closure_Q F s * ψ (x 0) + algebraMap dual_algebraic_closure_Q F t * ψ (x 1) = 0) : s = 0 ∧ t = 0 := by
    letI : Algebra L K := (algebraMap L K).toAlgebra
    letI : Algebra dual_algebraic_closure_Q F := (algebraMap dual_algebraic_closure_Q F).toAlgebra
    have k := lin 2 x (Fintype.linearIndependent_iff.2 fun v boolean_component_weight i => by
      rw [Fin.sum_univ_two] at boolean_component_weight
      have := hx (v 0) (v 1) boolean_component_weight
      fin_cases i
      exacts [this.1, this.2])
    have := Fintype.linearIndependent_iff.1 k ![s, t] (by rw [Fin.sum_univ_two]; exact hst)
    exact ⟨by simpa using this 0, by simpa using this 1⟩
  by_contra hn
  push_neg at hn
  have z := linear_combination_smooth_order_3 ![1, h] (fun s t hst => by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one] at hst
    by_cases ht : t = 0
    · subst ht
      exact ⟨by simpa using hst, rfl⟩
    · have t0 : algebraMap L K t ≠ 0 := by simpa using ht
      refine (hn (-s / t) ?_).elim
      rw [map_div₀, map_neg, div_eq_iff t0]
      linear_combination -hst) c (-1) (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one, mul_one, e, map_neg]
    ring)
  exact absurd z.2 (by simp)

theorem dual_pairing_compatibility_with_embedding (hM : dual_wronskian_transfer_dual_space_heights_3) (hc : proper_flat_pullback_cover_structure a ψ) {φ φ' : K} {x x' : Fin g → K}
    (h : eval_2 L φ x = eval_2 L φ' x') : eval_2 dual_algebraic_closure_Q (ψ φ) (ψ ∘ x) = eval_2 dual_algebraic_closure_Q (ψ φ') (ψ ∘ x') := by
  have neg {L F : Type} [Field L] [Field F] [Algebra L F] (u : F) (y : Fin g → F) : eval_2 L (-u) y = -eval_2 L u y :=
    neg_smul _ _
  have k := (hM L K dual_algebraic_closure_Q F a ψ g 2 ![φ, -φ'] ![x, x'] hc.1).1 (by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h, neg, add_neg_cancel])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at k
  rwa [map_neg, neg, add_neg_eq_zero] at k

theorem dual_pairing_nonzero_morphism (hB : dual_kaehler_jacobian_transcendence) (m : transcendence_basis_data_gaussian_theta_transformations L K g) : m.eval_2 ≠ 0 :=
  witness_nonzero hB m.isTranscendenceBasis.1 fun h => m.coeff_ne_zero (Subtype.ext h)

variable {φ₀ : F} {x₀ : Fin g → F}

theorem nondegeneracy_iff (hB : dual_kaehler_jacobian_transcendence) (hA : germ_adjoin_finite_dim) (hAB : dual_field_transfer) (hS : dual_valuation_bounds) (hc : proper_flat_pullback_cover_structure a ψ)
    (homogeneous_submodule_as_span : dual_height_scaling_characterization φ₀ x₀) (m : transcendence_basis_data_gaussian_theta_transformations L K g) : m.place_good_condition ↔ ∃ c : dual_algebraic_closure_Q, c ≠ 0 ∧
      eval_2 dual_algebraic_closure_Q (ψ m.coeff) (ψ ∘ fun j => (m.coord j : K)) = eval_2 dual_algebraic_closure_Q (algebraMap dual_algebraic_closure_Q F c * φ₀) x₀ := by
  obtain ⟨basis, norm⟩ := (hA L K g).1 m
  have kernel_nonzero : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have base := hAB L K F a ψ hc g (m.coeff : K) (fun j => (m.coord j : K))
  have hb : dual_algebraic_independent_finite_adjoin dual_algebraic_closure_Q (ψ ∘ fun j => (m.coord j : K)) := base.1.1 basis
  have hn : ψ m.coeff ≠ 0 := (map_ne_zero ψ).2 kernel_nonzero
  have arch (σ : dual_algebraic_closure_Q →+* ℂ) :
      dual_min_weight σ (ψ m.coeff) (ψ ∘ fun j => (m.coord j : K)) = m.embedding_weight_integral (σ.comp a) := by
    rw [base.2 basis kernel_nonzero σ, norm]
  constructor
  · intro r
    obtain ⟨c, e⟩ := (homogeneous_submodule_as_span.2.2 _ _).1 ⟨hb, hn, fun σ => by rw [arch]; exact r _⟩
    refine ⟨c, fun c0 => witness_nonzero hB hb.1 hn ?_, e⟩
    rw [e, c0, map_zero, zero_mul]
    exact zero_smul _ _
  · rintro ⟨c, c0, e⟩ s
    obtain ⟨σ, rfl⟩ := (hS L a).2.2.1 s
    rw [← arch, (homogeneous_submodule_as_span.2.2 _ _).2 c hb hn e σ]
    have p := homogeneous_submodule_as_span.1.2.2 σ
    refine ⟨ENNReal.mul_pos ?_ p.1.ne', ENNReal.mul_lt_top (by simp) p.2⟩
    simpa using c0

theorem specialization_preserved_under_scaling (hB : dual_kaehler_jacobian_transcendence) (hM : dual_wronskian_transfer_dual_space_heights_3) (hA : germ_adjoin_finite_dim) (hAB : dual_field_transfer) (hS : dual_valuation_bounds)
    (hc : proper_flat_pullback_cover_structure a ψ) (homogeneous_submodule_as_span : dual_height_scaling_characterization φ₀ x₀) {m m' : transcendence_basis_data_gaussian_theta_transformations L K g} {l : L} (hl : l ≠ 0)
    (e : m.eval_2 = algebraMap L K l • m'.eval_2) (r : m'.place_good_condition) : m.place_good_condition := by
  obtain ⟨c, c0, e'⟩ := (nondegeneracy_iff hB hA hAB hS hc homogeneous_submodule_as_span m').1 r
  refine (nondegeneracy_iff hB hA hAB hS hc homogeneous_submodule_as_span m).2 ⟨a l * c, mul_ne_zero ((map_ne_zero a).2 hl) c0, ?_⟩
  have k := dual_pairing_compatibility_with_embedding hM hc (φ := (m.coeff : K)) (φ' := algebraMap L K l * m'.coeff)
    (x := fun j => (m.coord j : K)) (x' := fun j => (m'.coord j : K)) (by rw [dual_map_scalar_mul]; exact e)
  have hl' : ψ (algebraMap L K l) = algebraMap dual_algebraic_closure_Q F (a l) := RingHom.congr_fun hc.1 l
  rw [k, map_mul, hl', dual_map_scalar_mul, e', ← dual_map_scalar_mul, ← mul_assoc, ← map_mul]

theorem exists_scalar_proportionality (hB : dual_kaehler_jacobian_transcendence) (hM : dual_wronskian_transfer_dual_space_heights_3) (hA : germ_adjoin_finite_dim) (hAB : dual_field_transfer) (hS : dual_valuation_bounds)
    (hc : proper_flat_pullback_cover_structure a ψ) (homogeneous_submodule_as_span : dual_height_scaling_characterization φ₀ x₀) {m m' : transcendence_basis_data_gaussian_theta_transformations L K g} (r : m.place_good_condition)
    (r' : m'.place_good_condition) : ∃ l : L, l ≠ 0 ∧ m.eval_2 = algebraMap L K l • m'.eval_2 := by
  obtain ⟨c, c0, e⟩ := (nondegeneracy_iff hB hA hAB hS hc homogeneous_submodule_as_span m).1 r
  obtain ⟨c', h_obtained_2, e'⟩ := (nondegeneracy_iff hB hA hAB hS hc homogeneous_submodule_as_span m').1 r'
  have basis' := ((hA L K g).1 m').1
  have hne' : (m'.coeff : K) ≠ 0 := fun h => m'.coeff_ne_zero (Subtype.ext h)
  obtain ⟨h, hh, -⟩ := ((hB L K g fun j => (m'.coord j : K)).2.2 basis').1 m.eval_2
  obtain ⟨u, hu⟩ : ∃ u, h = u * m'.coeff := ⟨h / m'.coeff, (div_mul_cancel₀ h hne').symm⟩
  have k := dual_pairing_compatibility_with_embedding hM hc (φ := (m.coeff : K)) (φ' := h) (x := fun j => (m.coord j : K))
    (x' := fun j => (m'.coord j : K)) hh
  have k' : algebraMap dual_algebraic_closure_Q F c • eval_2 dual_algebraic_closure_Q φ₀ x₀ = (ψ u * algebraMap dual_algebraic_closure_Q F c') • eval_2 dual_algebraic_closure_Q φ₀ x₀ := by
    rw [← dual_map_scalar_mul, ← dual_map_scalar_mul, ← e, mul_assoc, dual_map_scalar_mul (ψ u), ← e', ← dual_map_scalar_mul, ← map_mul, ← hu]
    exact k
  have degree_formula_local_embedding_approximation := smul_left_injective F (witness_nonzero (L := dual_algebraic_closure_Q) hB homogeneous_submodule_as_span.1.1.1 homogeneous_submodule_as_span.1.2.1) k'
  obtain ⟨l, hl⟩ := lifting_through_field_map hc (h := u) (c := c / c') (by
    rw [map_div₀, eq_div_iff ((map_ne_zero _).2 h_obtained_2), ← degree_formula_local_embedding_approximation])
  refine ⟨l, fun relative_measure_of_cell_submodule => c0 ?_, ?_⟩
  · rw [relative_measure_of_cell_submodule, map_zero] at hl
    rw [← hl, map_zero, zero_mul] at degree_formula_local_embedding_approximation
    exact (map_eq_zero _).1 degree_formula_local_embedding_approximation
  · rw [hh, hl, hu, dual_map_scalar_mul]
    rfl

theorem bracketing_existence_bound (h_fderiv_dot : dual_subfield_closure) (hc : proper_flat_pullback_cover_structure a ψ) (S : Finset F) :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (_ : IsGalois L L')
      (_ : FiniteDimensional L L') (a' : L' →+* dual_algebraic_closure_Q) (K' : Type) (_ : Field K') (_ : Algebra L' K')
      (_ : Algebra K K') (ψ' : K' →+* F), commuting_square_compatible (algebraMap L L') (algebraMap L K) (algebraMap L' K')
        (algebraMap K K') ∧ proper_flat_pullback_cover_structure a' ψ' ∧ (S : Set F) ⊆ Set.range ψ' := by
  obtain ⟨L₁, _, -, valuation_subalgebra_aeval, hS⟩ := (h_fderiv_dot L K F a ψ hc).1 S ∅
  let L₂ := IntermediateField.normalClosure ℚ L₁ dual_algebraic_closure_Q
  have le : L₁ ≤ L₂ := IntermediateField.le_normalClosure L₁
  haveI : NumberField L₂ := { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ L₂).injective }
  let b : L →+* L₂ := a.codRestrict L₂.toSubfield fun x => le (valuation_subalgebra_aeval ⟨x, rfl⟩)
  letI : Algebra L L₂ := b.toAlgebra
  have hb : (algebraMap L₂ dual_algebraic_closure_Q).comp (algebraMap L L₂) = a := by ext; rfl
  obtain ⟨⟨K', _, _, _, hK'⟩, lower_step_map⟩ := (h_fderiv_dot L K F a ψ hc).2 L₂ (algebraMap L L₂) (algebraMap L₂ dual_algebraic_closure_Q) hb
  obtain ⟨ψ', hc', -, hrange⟩ := lower_step_map K' hK'
  haveI : IsGalois L L₂ := IsGalois.tower_top_of_isGalois ℚ L L₂
  haveI : FiniteDimensional L L₂ := Module.Finite.of_restrictScalars_finite ℚ L L₂
  refine ⟨L₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, algebraMap L₂ dual_algebraic_closure_Q, K',
    inferInstance, inferInstance, inferInstance, ψ', hK', hc', fun y hy => ?_⟩
  rw [← RingHom.coe_fieldRange, hrange]
  exact Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono
    (show (L₁ : Set dual_algebraic_closure_Q) ⊆ Set.range (algebraMap L₂ dual_algebraic_closure_Q) from fun z hz => ⟨⟨z, le hz⟩, rfl⟩)))
    (hS hy)

end bounded_height_framework.gaussian_theta_transformations.Dual.dual_pairing_specialization

namespace bounded_height_framework.gaussian_theta_transformations.Dual

open dual_pairing_specialization

theorem dual_prop_f_holds : dual_prop_f_dual_space_heights_3 := by
  classical
  intro hB hM hA hAB hS h_fderiv_dot L K F _ _ _ _ _ _ a ψ hc g φ₀ x₀ homogeneous_submodule_as_span
  have h_descent_2 : number_field_descent_with_special_element := main_theorem_conjunction_of_height_prerequisites main_result_gaussian_theta_transformations_25
    (alias_galois_descent_chain extension_lift_property_holds fixed_points_in_range_holds) coordinate_preservation_main_result
    vector_proportionality_property scalar_relation_preservation_main_result
  obtain ⟨L', _, _, _, _, _, a', K', _, _, _, ψ', hK', hc', hsub⟩ :=
    bracketing_existence_bound h_fderiv_dot hc (insert φ₀ (Finset.univ.image x₀))
  obtain ⟨φ₁, hφ₁⟩ := hsub (Finset.mem_insert_self _ _)
  choose x₁ hx₁ using fun j => hsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x₀ (Finset.mem_univ j)))
  have hx : ψ' ∘ x₁ = x₀ := funext hx₁
  have h_tangent_schmidt : dual_algebraic_independent_finite_adjoin L' x₁ := ((hAB L' K' F a' ψ' hc' g φ₁ x₁).1).2 (hx ▸ homogeneous_submodule_as_span.1.1)
  have h_phi1_ne_zero : φ₁ ≠ 0 := fun h => homogeneous_submodule_as_span.1.2.1 (by rw [← hφ₁, h, map_zero])
  obtain ⟨m₁, exists_m1, w_m1_exists⟩ := ((hA L' K' g).2 φ₁ x₁ h_tangent_schmidt h_phi1_ne_zero).1
  have h_place_good_2 : m₁.place_good_condition := (nondegeneracy_iff hB hA hAB hS hc' homogeneous_submodule_as_span m₁).2 ⟨1, one_ne_zero, by
    rw [map_one, one_mul, exists_m1, hφ₁, ← hx]
    congr 1
    exact funext fun j => by simp [w_m1_exists]⟩
  obtain ⟨m, h_mem_7, -⟩ := h_descent_2 g L L' K K' (algebraMap K K') hK'
    (fun _ _ r r' => exists_scalar_proportionality hB hM hA hAB hS hc' homogeneous_submodule_as_span r r')
    (fun _ _ _ relative_measure_of_cell_submodule e r' => specialization_preserved_under_scaling hB hM hA hAB hS hc' homogeneous_submodule_as_span relative_measure_of_cell_submodule e r') ⟨m₁, h_place_good_2⟩
    (nonempty_transfer_across_extension_gaussian_theta_transformations_3 g L L' K K' (algebraMap K K') hK' ⟨m₁⟩)
  refine ⟨m, h_mem_7, fun m' => ⟨fun r' => ?_, fun ⟨l, e⟩ => ?_⟩⟩
  · obtain ⟨l, -, e⟩ := exists_scalar_proportionality hB hM hA hAB hS hc homogeneous_submodule_as_span r' h_mem_7
    exact ⟨l, e⟩
  · have relative_measure_of_cell_submodule : l ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_smul] at e
      exact dual_pairing_nonzero_morphism hB m' e
    exact specialization_preserved_under_scaling hB hM hA hAB hS hc homogeneous_submodule_as_span relative_measure_of_cell_submodule e h_mem_7

end bounded_height_framework.gaussian_theta_transformations.Dual
