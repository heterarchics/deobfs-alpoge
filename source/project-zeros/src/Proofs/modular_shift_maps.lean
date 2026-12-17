module
public import Proofs.crt_zmod_pair_embedding
public import Proofs.action_distance_zmod_shift
public import Proofs.free_lattice_independence
public import Proofs.surjection_measure_transfer

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

def shift_by_integer_map {σ : Type} {N : ℕ} {Δ : Type} (t : Δ → σ × Fin N → ℤ) {Q : σ × Fin N → ℕ}
    (X : ∀ k, ZMod (Q k)) (d : Δ) : ∀ k, ZMod (Q k) :=
  fun k => X k + ((t d k : ℤ) : ZMod (Q k))

def conditional_shift_map_spectral_character_approximation {σ : Type} [DecidableEq σ] {N : ℕ} (ch : Finset σ) {Q P : σ × Fin N → ℕ}
    (B : ∀ k, ZMod (Q k)) (X : ∀ k, ZMod (P k)) : ∀ k, ZMod (Q k) :=
  fun k => if k.1 ∈ ch then B k else B k + ((X k).val : ZMod (Q k))

namespace modular_tuple_shift_lift

open entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

section valuation_subring_residue_field

theorem cast_addition_compatibility {m n : ℕ} [NeZero m] (hmn : m = n) (x : ZMod m) (z : ℤ) :
    (((x + (z : ZMod m)).val : ℕ) : ZMod n) = ((x.val : ℕ) : ZMod n) + (z : ZMod n) := by
  subst hmn
  simp only [ZMod.natCast_zmod_val]

theorem cast_val_identity {m n : ℕ} [NeZero m] (hmn : m = n) (x : ZMod m) :
    (((x.val : ℕ) : ZMod n)).val = x.val := by
  subst hmn
  simp only [ZMod.natCast_zmod_val]

theorem linear_map_bijective {σ : Type} {N : ℕ} {Δ : Type} (t : Δ → σ × Fin N → ℤ) {Q : σ × Fin N → ℕ}
    (d : Δ) : Function.Bijective fun X : (∀ k, ZMod (Q k)) => shift_by_integer_map t X d := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun X k => X k - ((t d k : ℤ) : ZMod (Q k)), fun X => ?_, fun X => ?_⟩ <;>
  · funext k
    simp [shift_by_integer_map]

theorem conditional_shift_bijectivity {σ : Type} [DecidableEq σ] {N : ℕ} (ch : Finset σ) {Q P : σ × Fin N → ℕ}
    (X : ∀ k, ZMod (P k)) : Function.Bijective fun B : (∀ k, ZMod (Q k)) => conditional_shift_map_spectral_character_approximation ch B X := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun B k => if k.1 ∈ ch then B k else B k - ((X k).val : ZMod (Q k)), fun B => ?_, fun B => ?_⟩ <;>
  · funext k
    by_cases hk : k.1 ∈ ch <;> simp [conditional_shift_map_spectral_character_approximation, hk]

end valuation_subring_residue_field

section Box

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' ceiling_of_N : σ → ℕ)

def tuple_projection_map (p : (∀ k : σ × Fin N, ZMod (combined_modulus N ch q q' k)) × chinese_remainder_ch_type N ch q ceiling_of_N) :
    ∀ k : σ × Fin N, ZMod (q k.1) :=
  crt_combine_spectral_character_approximation N ch q q' ceiling_of_N (p.2, zmod_pair_embedding N ch q q' p.1)

def lift_pair_with_transform {Δ : Type} (t : Δ → σ × Fin N → ℤ)
    (p : (∀ k : σ × Fin N, ZMod (combined_modulus N ch q q' k)) × chinese_remainder_ch_type N ch q ceiling_of_N) (d : Δ) :
    (∀ k : σ × Fin N, ZMod (combined_modulus N ch q q' k)) × chinese_remainder_ch_type N ch q ceiling_of_N :=
  (shift_by_integer_map t p.1 d, p.2)

theorem lift_pair_commutes_with_transform {Δ : Type} (t : Δ → σ × Fin N → ℤ) (ht : ∀ d k, k.1 ∈ ch → t d k = 0)
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (p : (∀ k : σ × Fin N, ZMod (combined_modulus N ch q q' k)) × chinese_remainder_ch_type N ch q ceiling_of_N) (d : Δ) :
    tuple_projection_map N ch q q' ceiling_of_N (lift_pair_with_transform N ch q q' ceiling_of_N t p d) = shift_by_integer_map t (tuple_projection_map N ch q q' ceiling_of_N p) d := by
  funext k
  by_cases hk : k.1 ∈ ch
  · simp [tuple_projection_map, lift_pair_with_transform, crt_combine_spectral_character_approximation, zmod_pair_embedding, shift_by_integer_map, hk, ht d k hk]
  · simp only [tuple_projection_map, lift_pair_with_transform, crt_combine_spectral_character_approximation, zmod_pair_embedding, shift_by_integer_map, dif_neg hk]
    exact cast_addition_compatibility (by simp [combined_modulus, hk]) _ _

theorem evaluate_lift_via_first_component [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {Q : σ × Fin N → ℕ}
    (a : ∀ k, ZMod (Q k)) (p : (∀ k : σ × Fin N, ZMod (combined_modulus N ch q q' k)) × chinese_remainder_ch_type N ch q ceiling_of_N) :
    conditional_shift_map_spectral_character_approximation ch a (tuple_projection_map N ch q q' ceiling_of_N p) = conditional_shift_map_spectral_character_approximation ch a p.1 := by
  funext k
  by_cases hk : k.1 ∈ ch
  · simp [conditional_shift_map_spectral_character_approximation, hk]
  · simp only [conditional_shift_map_spectral_character_approximation, hk, if_false, tuple_projection_map, crt_combine_spectral_character_approximation, dif_neg hk, zmod_pair_embedding]
    rw [cast_val_identity (by simp [combined_modulus, hk]) (p.1 k)]

variable [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (ceiling_of_N α)]

theorem lift_preserves_property_modular_tuple_shift_lift (X : product_finite_type → (∀ k : σ × Fin N, ZMod (combined_modulus N ch q q' k)) × chinese_remainder_ch_type N ch q ceiling_of_N)
    (hX : uniform_random_variable X) : uniform_random_variable fun o => tuple_projection_map N ch q q' ceiling_of_N (X o) := by
  have hX' : uniform_random_variable (shifted_pair (fun o => (X o).1) (fun o => (X o).2)) := hX
  obtain ⟨h1, h2, h3⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp hX'
  have hi : Indep (fun o => (X o).2) (fun o => zmod_pair_embedding N ch q q' (X o).1) :=
    h3.symm.mono (indep_self _) (fun a b hab => congrArg (zmod_pair_embedding N ch q q') hab)
  have hp : uniform_random_variable (shifted_pair (fun o => (X o).2) (fun o => zmod_pair_embedding N ch q q' (X o).1)) :=
    indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨h2, preserves_coprime_condition N ch q q' _ h1, hi⟩
  exact crt_combine_preserves_property N ch q q' ceiling_of_N _ hp

def extend_y_with_rho {w : main_construction_data_additive_combinatorics_sieve} (y : approximation_data_field_sieve_construction w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) :
    approximation_data_field_sieve_construction w ((∀ k : σ × Fin N, ZMod (combined_modulus N ch q q' k)) × chinese_remainder_ch_type N ch q ceiling_of_N) :=
  matrix_word_data.add (y.preimage_2 (tuple_projection_map N ch q q' ceiling_of_N) (lift_preserves_property_modular_tuple_shift_lift N ch q q' ceiling_of_N))
    (matrix_word_data.perturbed_element_construction ρ Prod.snd matrix_word_data.zero_2)

theorem push_extend_y_agrees_on_Z {w : main_construction_data_additive_combinatorics_sieve} (y : approximation_data_field_sieve_construction w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0)
    (Z : product_finite_type → ∀ k : σ × Fin N, ZMod (combined_modulus N ch q q' k)) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    (matrix_word_data.push (extend_y_with_rho N ch q q' ceiling_of_N y ρ)).Y Z = (lifted_approximation_map N ch q q' ceiling_of_N y ρ).Y Z := by
  obtain ⟨U, hU, card_u_le_card_z⟩ := exists_independent_rename (chinese_remainder_ch_type N ch q ceiling_of_N) (show Loc Z ∧ _ from one_point_weighted_sum_probabilistic_independence_bounds).1
  have hex : ∃ U : product_finite_type → chinese_remainder_ch_type N ch q ceiling_of_N, uniform_random_variable (shifted_pair Z U) :=
    ⟨U, indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨one_point_weighted_sum_probabilistic_independence_bounds, hU, card_u_le_card_z.symm⟩⟩
  have hs : uniform_random_variable (shifted_pair hex.choose Z) := by
    obtain ⟨h1, h2, h3⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp hex.choose_spec
    exact indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨h2, h1, h3.symm⟩
  rw [lifted_map_evaluation_formula N ch q q' ceiling_of_N y ρ hex.choose Z hs]
  show matrix_word_data.pushforward_map_predicate_height_bounds (extend_y_with_rho N ch q q' ceiling_of_N y ρ) Z = _
  unfold matrix_word_data.pushforward_map_predicate_height_bounds
  rw [dif_pos hex]
  show preserves_truncation Z (y.Y (fun o => tuple_projection_map N ch q q' ceiling_of_N (Z o, hex.choose o)) ⊞₂
    ((0 : w.A.M.F) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => hex.choose o)) = _
  rw [midpoint_zero_left]
  rfl

theorem push_extend_y_distance_zero {w : main_construction_data_additive_combinatorics_sieve} (y : approximation_data_field_sieve_construction w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) :
    matrix_word_data.corner_distance_structure (matrix_word_data.push (extend_y_with_rho N ch q q' ceiling_of_N y ρ)) (lifted_approximation_map N ch q q' ceiling_of_N y ρ) 0 := by
  intro Z one_point_weighted_sum_probabilistic_independence_bounds
  rw [push_extend_y_agrees_on_Z N ch q q' ceiling_of_N y ρ Z one_point_weighted_sum_probabilistic_independence_bounds, dist_self]

end Box

end modular_tuple_shift_lift

theorem le_preserved_under_extend_y {w : main_construction_data_additive_combinatorics_sieve} (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ)
    (q q' ceiling_of_N : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (ceiling_of_N α)]
    (y : approximation_data_field_sieve_construction w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) {Δ : Type} [Fintype Δ] (η : approximation_data_field_sieve_construction w Δ)
    (t : Δ → σ × Fin N → ℤ) (ht : ∀ d k, k.1 ∈ ch → t d k = 0) (δ : ℝ)
    (h : Le (shift_by_integer_map t) y η δ) : Le (shift_by_integer_map t) (lifted_approximation_map N ch q q' ceiling_of_N y ρ) η δ := by
  have hb : ∀ d : Δ, Function.Bijective fun a => modular_tuple_shift_lift.lift_pair_with_transform N ch q q' ceiling_of_N t a d :=
    fun d => (modular_tuple_shift_lift.linear_map_bijective t d).prodMap Function.bijective_id
  have hF : Le (modular_tuple_shift_lift.lift_pair_with_transform N ch q q' ceiling_of_N t)
      (y.preimage_2 (modular_tuple_shift_lift.tuple_projection_map N ch q q' ceiling_of_N) (modular_tuple_shift_lift.lift_preserves_property_modular_tuple_shift_lift N ch q q' ceiling_of_N)) η δ := by
    refine ⟨hb, fun A X h_mul_le_16 => ?_⟩
    obtain ⟨hA, hX, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h_mul_le_16
    have hgA : uniform_random_variable (shifted_pair (fun o => modular_tuple_shift_lift.tuple_projection_map N ch q q' ceiling_of_N (A o)) X) :=
      indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨modular_tuple_shift_lift.lift_preserves_property_modular_tuple_shift_lift N ch q q' ceiling_of_N A hA, hX,
        hi.mono (fun a b hab => congrArg (modular_tuple_shift_lift.tuple_projection_map N ch q q' ceiling_of_N) hab)
          (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_self X)⟩
    have h_sum_elim_eq : (fun o => modular_tuple_shift_lift.tuple_projection_map N ch q q' ceiling_of_N (modular_tuple_shift_lift.lift_pair_with_transform N ch q q' ceiling_of_N t (A o) (X o))) =
        fun o => shift_by_integer_map t (modular_tuple_shift_lift.tuple_projection_map N ch q q' ceiling_of_N (A o)) (X o) :=
      funext fun o => modular_tuple_shift_lift.lift_pair_commutes_with_transform N ch q q' ceiling_of_N t ht (A o) (X o)
    have hy := h.2 _ X hgA
    show dist (y.Y (fun o => modular_tuple_shift_lift.tuple_projection_map N ch q q' ceiling_of_N (A o)) ⊞₂ η.Y X)
      (y.Y (fun o => modular_tuple_shift_lift.tuple_projection_map N ch q q' ceiling_of_N (modular_tuple_shift_lift.lift_pair_with_transform N ch q q' ceiling_of_N t (A o) (X o))) ⊞₂
        η.Y X) ≤ δ
    rw [h_sum_elim_eq]
    exact hy
  have hP : Le (modular_tuple_shift_lift.lift_pair_with_transform N ch q q' ceiling_of_N t)
      (matrix_word_data.perturbed_element_construction ρ Prod.snd (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w ((∀ k : σ × Fin N, ZMod (combined_modulus N ch q q' k)) ×
        chinese_remainder_ch_type N ch q ceiling_of_N))) (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w Δ) 0 :=
    matrix_word_data.surjection_transfer.le_invariant_measure_zero_error hb ρ Prod.snd (fun _ _ => rfl)
  have hn : matrix_word_data.corner_distance_structure (matrix_word_data.add η matrix_word_data.zero_2) η 0 := by
    intro X _
    show dist (η.Y X ⊞₂ (0 : w.A.M.F)) (η.Y X) ≤ 0
    rw [op_zero_right, dist_self]
  have hH := matrix_word_data.le_approximate_triangle_y (matrix_word_data.le_additivity hF hP) hn
  have h_push_eq := matrix_word_data.le_fst_projection (fst_projection_fn := shift_by_integer_map t) (fun d => modular_tuple_shift_lift.linear_map_bijective t d)
    (fun _ _ => rfl) hH
  exact matrix_word_data.le_monotone_in_delta (matrix_word_data.le_approximate_triangle h_push_eq (modular_tuple_shift_lift.push_extend_y_distance_zero N ch q q' ceiling_of_N y ρ)) (by norm_num)

theorem le_preserved_under_extend_y_second_form {w : main_construction_data_additive_combinatorics_sieve} (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ)
    (q q' ceiling_of_N : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (ceiling_of_N α)]
    (y : approximation_data_field_sieve_construction w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) {Q : σ × Fin N → ℕ} [∀ k, NeZero (Q k)]
    (ξ : approximation_data_field_sieve_construction w (∀ k, ZMod (Q k))) (δ : ℝ) (h : Le (conditional_shift_map_spectral_character_approximation ch) ξ y δ) :
    Le (conditional_shift_map_spectral_character_approximation ch) ξ (lifted_approximation_map N ch q q' ceiling_of_N y ρ) δ := by
  have hb : ∀ p : (∀ k : σ × Fin N, ZMod (combined_modulus N ch q q' k)) × chinese_remainder_ch_type N ch q ceiling_of_N,
      Function.Bijective fun a : (∀ k, ZMod (Q k)) => conditional_shift_map_spectral_character_approximation ch a p.1 :=
    fun p => modular_tuple_shift_lift.conditional_shift_bijectivity ch p.1
  have hF : Le (fun (a : ∀ k, ZMod (Q k))
      (p : (∀ k : σ × Fin N, ZMod (combined_modulus N ch q q' k)) × chinese_remainder_ch_type N ch q ceiling_of_N) => conditional_shift_map_spectral_character_approximation ch a p.1) ξ
      (y.preimage_2 (modular_tuple_shift_lift.tuple_projection_map N ch q q' ceiling_of_N) (modular_tuple_shift_lift.lift_preserves_property_modular_tuple_shift_lift N ch q q' ceiling_of_N)) δ := by
    refine ⟨hb, fun A X h_mul_le_16 => ?_⟩
    obtain ⟨hA, hX, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h_mul_le_16
    have h_g_le_x : uniform_random_variable (shifted_pair A fun o => modular_tuple_shift_lift.tuple_projection_map N ch q q' ceiling_of_N (X o)) :=
      indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨hA, modular_tuple_shift_lift.lift_preserves_property_modular_tuple_shift_lift N ch q q' ceiling_of_N X hX,
        hi.mono (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_self A)
          (fun a b hab => congrArg (modular_tuple_shift_lift.tuple_projection_map N ch q q' ceiling_of_N) hab)⟩
    have h_sum_elim_eq : (fun o => conditional_shift_map_spectral_character_approximation ch (A o) (X o).1) =
        fun o => conditional_shift_map_spectral_character_approximation ch (A o) (modular_tuple_shift_lift.tuple_projection_map N ch q q' ceiling_of_N (X o)) :=
      funext fun o => (modular_tuple_shift_lift.evaluate_lift_via_first_component N ch q q' ceiling_of_N (A o) (X o)).symm
    have hy := h.2 A _ h_g_le_x
    show dist (ξ.Y A ⊞₂ y.Y (fun o => modular_tuple_shift_lift.tuple_projection_map N ch q q' ceiling_of_N (X o)))
      (ξ.Y (fun o => conditional_shift_map_spectral_character_approximation ch (A o) (X o).1) ⊞₂ y.Y (fun o => modular_tuple_shift_lift.tuple_projection_map N ch q q' ceiling_of_N (X o))) ≤ δ
    rw [h_sum_elim_eq]
    exact hy
  have hP : Le (fun (a : ∀ k, ZMod (Q k))
      (p : (∀ k : σ × Fin N, ZMod (combined_modulus N ch q q' k)) × chinese_remainder_ch_type N ch q ceiling_of_N) => conditional_shift_map_spectral_character_approximation ch a p.1)
      (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w (∀ k, ZMod (Q k)))
      (matrix_word_data.perturbed_element_construction ρ Prod.snd (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w ((∀ k : σ × Fin N, ZMod (combined_modulus N ch q q' k)) ×
        chinese_remainder_ch_type N ch q ceiling_of_N))) 0 :=
    ⟨hb, fun _ _ _ => le_of_eq (dist_self _)⟩
  have hn : matrix_word_data.corner_distance_structure (matrix_word_data.add ξ matrix_word_data.zero_2) ξ 0 := by
    intro X _
    show dist (ξ.Y X ⊞₂ (0 : w.A.M.F)) (ξ.Y X) ≤ 0
    rw [op_zero_right, dist_self]
  have hH := matrix_word_data.le_approximate_triangle (matrix_word_data.le_additivity hF hP) hn
  have h_push_eq := matrix_word_data.le_snd_projection (fst_projection_fn := conditional_shift_map_spectral_character_approximation ch) (fun _ _ => rfl) hH
  exact matrix_word_data.le_monotone_in_delta (matrix_word_data.le_approximate_triangle_y h_push_eq (modular_tuple_shift_lift.push_extend_y_distance_zero N ch q q' ceiling_of_N y ρ)) (by norm_num)

end spectral_character_approximation
