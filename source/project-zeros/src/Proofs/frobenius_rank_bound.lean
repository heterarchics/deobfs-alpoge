module
public import Proofs.galois_image_set_mod_p
public import Proofs.crt_vector_independence
public import Proofs.onepoint_measure_construction
public import Proofs.lattice_embedding_construction
public import Proofs.kernel_element_norm_bound
public import Proofs.galois_house_bounds
public import Proofs.matrix_product_mod_p

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)
variable {H' k : ℕ} {G : Subgroup equiv_relabeling_as_monodromy_matrix} [Fintype G]

def embed_fin_k_into_fin_Hprime (hk : k ≤ H') (i : Fin k) : w.D → Fin H' := fun _ => ⟨i, lt_of_lt_of_le i.2 hk⟩

def pair_with_false_and_unit (hk : k ≤ H') : Fin k → (Bool × (w.D → Fin H')) × G := fun i => ((false, w.embed_fin_k_into_fin_Hprime hk i), 1)

theorem house_bound_matrix_entries {Y : ℕ} (hY : 1 ≤ Y) {a : 𝓞 L} (ha : NumberField.house (a : L) ≤ (Y : ℝ) ^ 2) (i j : Fin 2) :
    NumberField.house (((!![1, -a; 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)) i j : 𝓞 L) : L) ≤ ((Y ^ 2 : ℕ) : ℝ) := by
  have h1 : (1 : ℝ) ≤ ((Y ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hY
  have house_one_le_one_house_function_and_theta_polynomials : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_pow (1 : L) 0
  have house_zero_eq_zero_house_function_and_theta_polynomials : NumberField.house (0 : L) = 0 := by simp [NumberField.house]
  have hneg : NumberField.house (-(a : L)) = NumberField.house (a : L) := by simp [NumberField.house]
  fin_cases i <;> fin_cases j <;> simp [house_one_le_one_house_function_and_theta_polynomials, house_zero_eq_zero_house_function_and_theta_polynomials, hneg] <;> push_cast <;> linarith

end main_construction_data_additive_combinatorics_sieve

namespace main_construction_data_additive_combinatorics_sieve.bounded_ideal_data
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {Y : ℕ} {ζ : ℝ}
  (T : w.bounded_ideal_data ω Y ζ)
variable {H' k : ℕ} {G : Subgroup equiv_relabeling_as_monodromy_matrix} [Fintype G]

open Classical in
def select_injective_index (β : L ≃ₐ[ℚ] L) (hk : k ≤ H') (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    Fin k → (Bool × (w.D → Fin H')) × G :=
  if Function.Injective (fun i => T.slope_at_prime (w.pair_with_element_from_galois β (x i).1)) then x else w.pair_with_false_and_unit hk

theorem select_injective_index_is_injective (β : L ≃ₐ[ℚ] L) (hD : 0 < Fintype.card w.D) (hk : k ≤ H')
    (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    Function.Injective (fun i => T.slope_at_prime (w.pair_with_element_from_galois β (T.select_injective_index β hk x i).1)) := by
  unfold select_injective_index
  split_ifs with h
  · exact h
  · intro i j hij
    have hs : ∑ c, w.basis_poly_term β c ≠ 0 := by
      intro h0
      obtain ⟨c⟩ : Nonempty w.D := Fintype.card_pos_iff.mp hD
      have := Fintype.linearIndependent_iff.mp (w.basis_poly_term β).linearIndependent (fun _ => (1 : ℤ)) (by simpa using h0) c
      exact one_ne_zero this
    have hm : (T.m₀ : 𝓞 L) ≠ 0 := by exact_mod_cast T.m0_pos.ne'
    simp only [pair_with_false_and_unit, embed_fin_k_into_fin_Hprime, pair_with_element_from_galois, element_from_galois_index, bounded_ideal_data.slope_at_prime, Bool.false_eq_true, ite_false] at hij
    rw [← Finset.smul_sum, ← Finset.smul_sum] at hij
    have h2 := smul_left_injective ℤ hs (mul_left_cancel₀ hm hij)
    exact Fin.ext (by omega)

theorem loc_property_of_transformed_pair (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) : Loc (T.shifted_family β N' l) := by
  obtain ⟨I₀, h₀⟩ := T.v_beta_N_prime_loc β (N' := N') 0
  obtain ⟨I₁, h₁⟩ := T.v_beta_N_prime_loc β (N' := N') 1
  refine ⟨I₀ ∪ I₁, fun x y hxy => ?_⟩
  have e0 : T.U β N' x = T.U β N' y := by
    simpa [bounded_ideal_data.V] using h₀ (fun i hi => hxy i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi))
  have e1 : T.U' β N' x - T.U β N' x = T.U' β N' y - T.U β N' y := by
    simpa [bounded_ideal_data.V] using h₁ (fun i hi => hxy i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi))
  have e2 : T.U' β N' x = T.U' β N' y := by linear_combination e1 + e0
  unfold bounded_ideal_data.shifted_family bounded_ideal_data.divisibility_witness
  rw [e0, e2]

theorem frobenius_rank_bound (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (l : Bool × 𝓞 L) :
    norm_from_origin (w.W.F (path_x.F (Setoid.ker (T.shifted_family β N' l)))) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  exact additive_combinatorics_sieve.Field.field_galois_approximation.scaled_count_norm_bounds.kernel_element_norm_bound T β hY hN l

theorem frobenius_rank_bound_after_move {N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') {θ : ℝ≥0} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (g : equiv_relabeling_as_monodromy_matrix) :
    norm_from_origin (w.W.F (((path_x.transcendence_degree ⊤ (w.bounded_finset_field_sieve_construction Y N')).scaling θ).move g.1)) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  exact additive_combinatorics_sieve.Field.field_galois_approximation.scaled_count_norm_bounds.moved_element_norm_bound w hY hN hθ hθ₁ g

theorem moved_object_has {N' : ℕ} {θ : ℝ≥0} (hθ : 0 < θ) (g : equiv_relabeling_as_monodromy_matrix) :
    (((path_x.transcendence_degree ⊤ (w.bounded_finset_field_sieve_construction Y N')).scaling θ).move g.1).is_admissible_path_admissible_path_inner_product := by
  exact additive_combinatorics_sieve.galois_house_bounds.moved_element_has_bounded_norm Y (w.scaled_count Y N') hθ g

def construct_lattice_instance_crt_twisted_module_construction (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (t : ℝ) (θ : ℝ≥0) (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (hD : 0 < Fintype.card w.D) (hk : k ≤ H') (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (h_coeff_bound_2 : ∀ b : Bool × (w.D → Fin H'), NumberField.house ((T.slope_at_prime (w.pair_with_element_from_galois β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (chi_exists : ∀ b : Bool × (w.D → Fin H'), T.slope_at_prime (w.pair_with_element_from_galois β b) ≠ 0)
    (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    matrix_data_structure_field_galois_approximation w (Y ^ 2) t (k * t) (Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2)) where
  k := k
  parameterized_level_map i := !![1, -T.slope_at_prime (w.pair_with_element_from_galois β (T.select_injective_index β hk x i).1); 0, 1]
  det_eq i := by simp [Matrix.det_fin_two]
  reduced_matrix_construction i j hij h := hij (T.select_injective_index_is_injective β hD hk x (by simpa [eq_comm] using h))
  house_bound_by_infinite_places_place_valuation_product_bounds v i j := main_construction_data_additive_combinatorics_sieve.house_bound_matrix_entries (L := L) (by omega) (h_coeff_bound_2 _) i j
  k_t_eq_lam := rfl
  scaled_cycle i := path_x.F (Setoid.ker (T.shifted_family β N' (w.pair_with_element_from_galois β (T.select_injective_index β hk x i).1)))
  path_index i := ((path_x.transcendence_degree ⊤ (w.bounded_finset_field_sieve_construction Y N')).scaling θ).move ((T.select_injective_index β hk x i).2 : equiv_relabeling_as_monodromy_matrix).1
  plus i := ⟨kernel_quotient_valid (T.loc_property_of_transformed_pair β _), bounded_ideal_data.moved_object_has (w := w) (Y := Y) (N' := N') hθ _⟩
  ball_bounds i := ⟨T.frobenius_rank_bound β hY hN _, bounded_ideal_data.frobenius_rank_bound_after_move (w := w) (N' := N') hY hN hθ hθ₁ _⟩
  read i := by simpa using chi_exists _

theorem house_bound_under_parameters (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.supported_by_K_only) (hd : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only)
    (hζ : ζ ≤ S⁻¹ ^ 300) (hS : 100 ≤ S) (h3 : 3 * w.supported_by_K_only ^ 2 * w.floor_scaled_power_field_sieve_construction Y S ≤ w.root_threshold Y)
    (h2 : 2 * w.supported_by_K_only * w.root_threshold Y ≤ (Y : ℝ) ^ 2) (b : Bool × (w.D → Fin (w.floor_scaled_power_field_sieve_construction Y S))) :
    NumberField.house ((T.slope_at_prime (w.pair_with_element_from_galois β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2 := by
  exact additive_combinatorics_sieve.Field.field_galois_approximation.galois_house_bounds.house_bound_Y_squared T β hc1 hd hζ hS h3 h2 b

theorem nonvanishing_under_parameters (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.supported_by_K_only) (hd : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only)
    (hS : 100 ≤ S) (hc : w.supported_by_K_only ^ 10 ≤ S) (h3 : 3 * w.supported_by_K_only ^ 2 * w.floor_scaled_power_field_sieve_construction Y S ≤ w.root_threshold Y)
    (b : Bool × (w.D → Fin (w.floor_scaled_power_field_sieve_construction Y S))) :
    T.slope_at_prime (w.pair_with_element_from_galois β b) ≠ 0 := by
  exact additive_combinatorics_sieve.Field.field_galois_approximation.galois_house_bounds.nonzero_galois_house_bounds T β hc1 hd hS hc h3 b

theorem lattice_readout_equivalence (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {t : ℝ} {θ : ℝ≥0} (hY : 2 ≤ Y)
    (hN : 2 ≤ N') (hD : 0 < Fintype.card w.D) (hk : k ≤ H') (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (h_coeff_bound_2 : ∀ b : Bool × (w.D → Fin H'), NumberField.house ((T.slope_at_prime (w.pair_with_element_from_galois β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (chi_exists : ∀ b : Bool × (w.D → Fin H'), T.slope_at_prime (w.pair_with_element_from_galois β b) ≠ 0) {P : Nat.Primes} {n : ℕ} (hIn : w.tendsto_to_zero_transverse_tendsto ω)
    (hP : P ∈ ω.S) (hn : 1 ≤ n) {N'' : Finset (ZMod P)}
    (hoff : ∀ b : Bool × (w.D → Fin H'), ((T.coefficient_mod_p P n (w.pair_with_element_from_galois β b) : ℤ) : ZMod P) ∉ N'')
    (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    (T.construct_lattice_instance_crt_twisted_module_construction β N' t θ hY hN hD hk hθ hθ₁ h_coeff_bound_2 chi_exists x).good_function_structure_probabilistic_independence_bounds P ↔
      injective_classification_in_set (span_relation_cone_pairing_decomposition.character_evaluation_onepoint (P : ℕ) (T.coefficient_mod_p P n ∘ w.pair_with_element_from_galois β) G) (span_relation_cone_pairing_decomposition.complement_set_one_point (P : ℕ) N'') (T.select_injective_index β hk x) := by
  exact additive_combinatorics_sieve.Field.field_galois_approximation.matrix_modular_equivalence.matrix_product_equivalence_mod_p (G := G) T β (T.construct_lattice_instance_crt_twisted_module_construction β N' t θ hY hN hD hk hθ hθ₁ h_coeff_bound_2 chi_exists x)
    (T.select_injective_index β hk x) (fun _ => rfl) hIn hP hn hoff

theorem select_injective_index_identity_when_predicate_holds (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} {n : ℕ} (hk : k ≤ H') {N'' : Finset (ZMod P)}
    {x : Fin k → (Bool × (w.D → Fin H')) × G}
    (hx : injective_classification_in_set (span_relation_cone_pairing_decomposition.character_evaluation_onepoint (P : ℕ) (T.coefficient_mod_p P n ∘ w.pair_with_element_from_galois β) G) (span_relation_cone_pairing_decomposition.complement_set_one_point (P : ℕ) N'') x) :
    T.select_injective_index β hk x = x := by
  unfold select_injective_index
  rw [if_pos]
  intro i j hij
  apply hx.1
  dsimp only at hij
  simp only [Function.comp, span_relation_cone_pairing_decomposition.character_evaluation_onepoint, bounded_ideal_data.coefficient_mod_p, hij]

end main_construction_data_additive_combinatorics_sieve.bounded_ideal_data

end additive_combinatorics_sieve.Field.field_galois_approximation
