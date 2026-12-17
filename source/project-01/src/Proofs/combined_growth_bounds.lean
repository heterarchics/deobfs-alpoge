import Proofs.structure_transfer_isomorphism
import Proofs.factorial_composite_bound

namespace matrix_quadratic_forms_2

open discriminant_bound_number_field NumberField Module galois_stabilizer_arithmetic lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure generic_point_structure

variable {g M d m B : ℕ} {C : ℕ → ℕ}

theorem height_bound_property_matrix_quadratic_forms_2.bound_growth (h : height_bound_property_matrix_quadratic_forms_2 (8 * g) M C) (hM : M ≠ 0) (z_sub_x_ne_zero : 8 ∣ M)
    (hB : ∀ n ≤ iterated_bound_fn (g + M + d), C n ≤ B) :
    bounded_height_point_existence g M d (iterated_bound_fn (g + M + d)) (iterated_bound_fn (g + M + d) * B) := by
  rintro K _ A S σ U t u hK rfl good x
  obtain ⟨e, rfl⟩ : ∃ e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ, e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K algebraic_closure_Q_galois_stabilizer_arithmetic := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := lattice_reindexing_linear_maps.K.exists_rational_lift_of_complex_ex e
  obtain ⟨_, _, X, ρ, k⟩ := number_field_bracketing_existence (g := galois_stabilizer_spec.dim A) (embed_real_vector A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, h_sl2_point, h_evaluation, sl2_eval_result⟩ := evaluation_of_sl2_at_point (n := Fin (8 * galois_stabilizer_spec.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ := matrix_factorization_kernel_characterization k z.sg z₂ z₃ h_evaluation h_sl2_point sl2_eval_result (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, field_sum_sq_bound⟩ := number_field_extension_with_discriminant_bound (n := galois_stabilizer_spec.dim A + M + d) (hK.trans (by omega))
    (by omega) hM (by omega) z_sub_x_ne_zero good z (by omega) one_ne_zero (by omega) fun γ a b => z₁ γ ⟨b, a⟩
  exact ⟨L, inferInstance, y, N, P, deg.trans le_self_add, p₁, p₂, p₃, h.le hB y deg (by positivity) field_sum_sq_bound⟩

theorem height_bound_property_matrix_quadratic_forms_2.bound_growth_with_offset (h : height_bound_property_matrix_quadratic_forms_2 g M C) (hM : M ≠ 0) (z_sub_x_ne_zero : 8 ∣ M) (hm : m ≠ 0)
    (hB : ∀ n ≤ iterated_bound_fn (g + M + d + m), C n ≤ B) :
    bounded_height_point_with_matrix g M d m (iterated_bound_fn (g + M + d + m)) (iterated_bound_fn (g + M + d + m) * B) := by
  rintro K _ A S σ U t u Ω N hK rfl good x sym_implies hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ := existence_of_abelian_variety_with_torsion (A := embed_real_vector A) (g := galois_stabilizer_spec.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ sym_implies hN hm ker exp
  obtain ⟨L, _, y, e, deg, field_sum_sq_bound⟩ := number_field_extension_with_discriminant_bound (n := galois_stabilizer_spec.dim A + M + d + m) (hK.trans (by omega))
    (by omega) hM (by omega) z_sub_x_ne_zero good (b.unit_is_type_fn hm q) (by omega) hm (by omega) fun _ => b.torus_section hm q
  exact ⟨L, inferInstance, y, e, deg.trans le_self_add, h.le hB y deg (by positivity) field_sum_sq_bound⟩

def growth_bound_index (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g n : ℕ) : ℕ :=
  iterated_bound_fn n + iterated_bound_fn n * ((List.range (iterated_bound_fn n + 1)).map (specialized_composite_bound e C g)).sum

def combined_growth_bound_matrix_quadratic_forms (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (x : ℕ × ℕ × ℕ) : ℕ :=
  growth_bound_index e C (8 * x.1) (x.1 + factorial_bound_product e (8 * x.1) + x.2.1) +
    growth_bound_index e C x.1 (x.1 + factorial_bound_product e x.1 + x.2.1 + x.2.2)

theorem combined_bound_is_valid {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : elimination_height_bounds.determinant_height_bound_statement e C) :
    computable_enumeration_number_fields.theta_algebraicity_bound_property (combined_growth_bound_matrix_quadratic_forms e C) :=
  have h := enumeration_is_surjective h
  computable_enumeration_number_fields.combined_height_bound_existence_computable_enumeration_number_fields
    (fun g => ⟨_, (h _).1, (h _).2.1, fun _ _ => (h (8 * g)).2.2.bound_growth (h _).1 (h _).2.1 fun _ => le_sum_range_map_matrix_quadratic_forms_2 _⟩)
    fun g => ⟨_, (h g).1, (h g).2.1, fun _ _ hk => (h g).2.2.bound_growth_with_offset (h g).1 (h g).2.1 hk fun _ => le_sum_range_map_matrix_quadratic_forms_2 _⟩

attribute [local irreducible] Computable iterated_bound_fn specialized_composite_bound factorial_bound_product in
theorem combined_bound_computable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (he : Computable e) (hC : Computable₂ C) :
    Computable (combined_growth_bound_matrix_quadratic_forms e C) := by
  have hM := enumeration_computable he
  have hP : Computable fun x : ℕ × ℕ => iterated_bound_fn x.2 := iterated_bound_fn_is_computable.comp .snd
  have hB : Computable₂ (growth_bound_index e C) := number_field_discriminant_height_bounds.prime_ideal_containment_set.add hP (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul hP (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_nat_list_sum (number_field_discriminant_height_bounds.prime_ideal_containment_set.map
    (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_list_range_computable_function_closure_5 (Computable.succ.comp hP)) (h := fun x n => specialized_composite_bound e C x.1 n)
      ((computable_of_computable_matrix_quadratic_forms_3 he hC).comp (Computable.fst.comp .fst) .snd))))
  exact number_field_discriminant_height_bounds.prime_ideal_containment_set.add (hB.comp (by fun_prop) (by fun_prop)) (hB.comp .fst (by fun_prop))

end matrix_quadratic_forms_2
