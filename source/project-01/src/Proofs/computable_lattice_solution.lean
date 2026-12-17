import Proofs.computable_classification_abelian
import Proofs.subadditive_height_bound
import Proofs.computable_quadratic_forms

namespace matrix_quadratic_forms_2

open Matrix NumberField Module discriminant_bound_number_field galois_stabilizer_arithmetic lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure generic_point_structure

def lattice_condition_prop (b n h : ℕ) : Prop := bounded_number_field_property b n fun {g} Λ => ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
  is_polarizable_by Λ Ω ∧ bounded_height_representation_matrix_quadratic_forms h Ω ∧ star_analytic_gauge_data (extend_omega Ω) j ∧ bounded_integral_multiples j (-J _ ℤ) h

attribute [local irreducible] Computable in
theorem computable_bound_exists_matrix_quadratic_forms_2 : ∃ H : (ℕ × ℕ) × ℕ → ℕ, Computable H ∧ ∀ M C, height_bound_family M C → (∀ g, bounding_constant_definition g ∣ M g) →
    ∀ b m D n, power_tower_base (bounding_function_n b + m) = D → (∀ g ≤ 32 * b, M g ≤ m) → (∀ g ≤ 32 * b, ∀ d ≤ D, C g d ≤ n) →
      (∀ g ≤ 32 * b, M g ^ g * M g ^ g * (M g ^ g * M g ^ g) ≤ n) → lattice_condition_prop b n (H ((n, b), D)) := by
  obtain ⟨S, hS, s⟩ := conditional_set_family
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((bounded_integer_lists_iterated ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, galois_stabilizer_arithmetic.prime_ideal_containment_set.computable_nat_list_sum (galois_stabilizer_arithmetic.prime_ideal_containment_set.map computability_bounded_lists_params (galois_stabilizer_arithmetic.prime_ideal_containment_set.computable_list_length_computable_function_closure_5 .snd)), fun _ => rfl⟩
  obtain ⟨Y, hY, y⟩ : ∃ Y : (ℕ × ℕ) × ℕ → ℕ, Computable Y ∧ ∀ n b D, Y ((n, b), D) =
      discriminant_log_bound_coefficient D * (auxiliary_bound_expression_matrix_quadratic_forms b n * (auxiliary_bound_expression_matrix_quadratic_forms b n).factorial + auxiliary_bound_expression_matrix_quadratic_forms b n + 1) := by
    have bound_card_product_function_space := discriminant_log_bound_coefficient_is_computable
    have cp : Computable bounding_function_n := by
      unfold bounding_function_n
      fun_prop
    obtain ⟨P, mv_polynomial_C_valid, p⟩ : ∃ P : ℕ × ℕ → ℕ, Computable P ∧ ∀ n b, auxiliary_bound_expression_matrix_quadratic_forms b n = P (n, b) := by
      unfold auxiliary_bound_expression_matrix_quadratic_forms
      generalize discriminant_log_bound_coefficient = τ, bounding_function_n = d at bound_card_product_function_space cp ⊢
      exact ⟨fun x => d x.2 + x.1 + 3 ^ (τ (d x.2) * (x.1 * x.1.factorial + x.1 + 1)), by fun_prop, fun _ _ => rfl⟩
    simp only [p]
    generalize discriminant_log_bound_coefficient = τ at bound_card_product_function_space ⊢
    exact ⟨fun x => τ x.2 * (P x.1 * (P x.1).factorial + P x.1 + 1), by fun_prop, fun _ _ _ => rfl⟩
  refine ⟨fun x => S ((W (3 ^ (x.1.1 * (1 + Y x) + x.2)) + 1) ^ x.1.1 + 16 * x.1.2) + 3 ^ (x.1.1 * (1 + Y x) + x.2),
    by fun_prop, fun M C h level b m D n hD hm hc he K _ A σ U t u hb hA hK good x => ?_⟩
  specialize y n b D
  dsimp only
  generalize Y ((n, b), D) = Y at y ⊢
  have g₁ : 8 * galois_stabilizer_spec.dim A ≤ 32 * b := by omega
  have g₄ : 8 * galois_stabilizer_spec.dim A * 4 ≤ 32 * b := by omega
  obtain ⟨Ω, factor, own, k⟩ := matrix_lattice_dichotomy b n K A σ U t u hb hA hK good x
  obtain ⟨j, affine_transform, pr⟩ := polarized_implies_complex_structure_exists factor.1
  refine ⟨Ω, j, factor, ?_, affine_transform, ?_⟩
  · obtain ⟨M₀, z_sub_x_ne_zero, θ⟩ := h (8 * galois_stabilizer_spec.dim A)
    obtain ⟨L, _, z, rfl, deg, field_sum_sq_bound⟩ := own _ (bounding_function_n b + m) M₀ z_sub_x_ne_zero
      (le_add_right (le_add_left (by omega))) (le_add_left (hm _ g₁))
    rw [hD] at deg field_sum_sq_bound
    have le : n ≤ auxiliary_bound_expression_matrix_quadratic_forms b n := le_add_right le_add_self
    exact (z.period_matrix_height_bound M₀ z_sub_x_ne_zero (le_add_left deg) (θ.log_height_quadratic_bound z (hc _ g₁ _ deg)
      (field_sum_sq_bound.trans (Nat.cast_le.2 (by rw [y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, z_sub_x_ne_zero, θ⟩ := h (8 * galois_stabilizer_spec.dim A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (bounded_lattice_from_property (b := bounding_function_n b + m) M₀ z_sub_x_ne_zero le_self_add
    (le_add_left (hm _ g₄)))
  refine (s _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr (affine_transform.shifted_n.isotropic_implies_rank_bound
    (H := 3 ^ (n * (1 + Y) + D)) M₀ z_sub_x_ne_zero (level _) (le_add_right ?_) fun V ⟨hV, N, hN, lattice_span⟩ => ?_)).mono le_self_add
  · rw [height_bound_exponent_matrix_quadratic_forms, ← w]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (he _ g₄))
  obtain ⟨L, _, z, rfl, deg, field_sum_sq_bound⟩ := p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hV fun z => by
      rw [lattice_span, ← lattice_mem_iff_integer_combination_matrix_quadratic_forms, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  rw [hD] at deg field_sum_sq_bound
  rw [← y] at field_sum_sq_bound
  exact ⟨L, ‹_›, z, rfl, (le_add_left deg).trans (Nat.lt_pow_self (by decide)).le,
    mul_height_from_log_height (θ.log_height_quadratic_bound z (hc _ g₄ _ deg) field_sum_sq_bound)⟩

theorem equiv_family_existence : ∃ β : ℕ → ℕ, (∀ n, β n ≤ n) ∧ computable_matrix_existence β ∧ ∀ M C, height_bound_family M C →
    (∀ g, bounding_constant_definition g ∣ M g) → ∀ b n, b ≤ n → auxiliary_bound_function_matrix_quadratic_forms M C b ≤ n → b ≤ β n := by
  classical
  obtain ⟨H, hH, h⟩ := computable_bound_exists_matrix_quadratic_forms_2
  obtain ⟨G, hG, le⟩ := computable_uniform_bound_exists_matrix_quadratic_forms (f := fun x => ((List.range (x.1 + 1)).map fun D => H (x, D)).sum)
    (prime_ideal_containment_set.computable_nat_list_sum (prime_ideal_containment_set.map (prime_ideal_containment_set.computable_list_range_computable_function_closure_5 (prime_ideal_containment_set.add .fst (.const 1))) (h := fun x D => H (x, D)) hH)) .id
  refine ⟨fun n => Nat.findGreatest (lattice_condition_prop · n (G n)) n, fun n => Nat.findGreatest_le n, ⟨G, hG, fun n =>
    Nat.findGreatest_spec (P := (lattice_condition_prop · n (G n))) n.zero_le fun K _ _ _ _ _ _ o => absurd o finrank_pos.not_ge⟩,
    fun M C θ level b n l p => Nat.le_findGreatest l fun K _ A σ U t u hb hA hK good x => ?_⟩
  have s {f : ℕ → ℕ} {i k : ℕ} (o : i ≤ k) : f i ≤ ∑ i ∈ .range (k + 1), f i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  have q := fun g (o : g ≤ 32 * b) => ((s o).trans le_add_self).trans p
  obtain ⟨Ω, j, a₁, a₂, a₃, a₄⟩ := h M C θ level b _ _ n rfl (fun _ => s)
    (fun g o d o' => ((s o').trans le_add_self).trans (q g o)) (fun g o => le_self_add.trans (q g o))
      K A σ U t u hb hA hK good x
  have := (le_sum_range_map_matrix_quadratic_forms_2 (fun D => H ((n, b), D)) (le_self_add.trans p)).trans (le n b l)
  exact ⟨Ω, j, a₁, a₂.mono this, a₃, a₄.mono this⟩

theorem main_result_31 : computable_solution_existence := by
  intro _ field
  obtain ⟨β, hβ, s, cubic_growth_dominance⟩ := equiv_family_existence
  obtain ⟨H, hH, complete⟩ := s.computable_height_bound_for_number_fields hβ
  obtain ⟨R, hR, search⟩ := computable_classification_assertion field
  have n : Computable fun x : (ℕ × ℕ) × galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ => x.2.2 := prime_ideal_containment_set.snd .snd
  have := hH.comp (n.pair (prime_ideal_containment_set.add (prime_ideal_containment_set.add n (prime_ideal_containment_set.computable_fst_computable_function_closure_5 .fst)) (prime_ideal_containment_set.snd .fst)))
  refine ⟨_, computable_fin_encoding.computable_flat_map_of_computable_list (prime_ideal_containment_set.computable_list_range_computable_function_closure_5 (prime_ideal_containment_set.add (prime_ideal_containment_set.computable_fst_computable_function_closure_5 .fst) (.const 1)))
    (hR.comp ((prime_ideal_containment_set.snd .fst).pair (Computable.snd.pair (this.comp .fst)))), fun b E α n _ h₂ =>
      ⟨fun x hx => ?_, fun e C gauss_norm p deg field_sum_sq_bound A good => ?_⟩⟩
  · obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨k, m, c, valid, trivial_cone_ring_equiv_extension⟩ := (search α n g _).1 x hx
    obtain ⟨A, good, h_dim_3⟩ := good_implies holds_matrix_quadratic_forms_3 g k m c _ n h₂ valid
    exact ⟨A, ⟨good.1.trans (Nat.lt_succ_iff.1 (List.mem_range.1 hg)), good.2⟩, trivial_cone_ring_equiv_extension A h_dim_3⟩
  · have l := cubic_growth_dominance _ _ (enumeration_satisfies_coverage gauss_norm) (second_factor_divides_scaled_enumeration e) b (n + b + E) (by omega)
      (le_add_left p)
    obtain ⟨k, m, c, valid, small, h_dim_3⟩ := complete _ n (n + b + E) A h₂ (by omega)
      (deg.trans (min_le_min_right _ l)) field_sum_sq_bound ⟨good.1.trans l, good.2⟩
    obtain ⟨x, hx, trivial_cone_ring_equiv_extension⟩ := (search α n _ _).2 k m c valid small
    exact ⟨x, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hx⟩, trivial_cone_ring_equiv_extension A h_dim_3⟩

end matrix_quadratic_forms_2
