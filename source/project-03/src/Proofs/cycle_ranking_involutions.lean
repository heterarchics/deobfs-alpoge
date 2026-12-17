module

public import Proofs.witness_complexity
public import Proofs.permutation_collision

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.galois_l_function
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.valuation_trivial

variable {ι X coproduct_type has_unit_determinant_submatrix : Type} [Fintype X]

def scaled_chain_ratio_function (z : X) : ℕ := Fintype.equivFin X z
lemma fintype_index_injective : (scaled_chain_ratio_function : X → ℕ).Injective := fun _ _ h => Equiv.injective _ (Fin.ext h)
lemma fintype_index_bounded (z : X) : scaled_chain_ratio_function z < card X := Fin.is_lt _

def cycle_ranking (ρ : X → X) : X → Fin 3 → ℕ := Classical.epsilon fun a => ∀ y, triple_complementary_flag (scaled_chain_ratio_function y) (a (ρ y)) (a y)

lemma cycle_ranking_properties (ρ : Equiv.Perm X) : (∀ y i, cycle_ranking ρ y i < card X) ∧
    (∀ b : X → Fin 3 → ℕ, (∀ y, triple_complementary_flag (scaled_chain_ratio_function y) (b (ρ y)) (b y)) ↔ b = cycle_ranking ρ) ∧
    ∀ y z, cycle_ranking ρ y 0 = cycle_ranking ρ z 0 → ρ.SameCycle y z := by
  obtain ⟨a, -, a1, a2, a3, -⟩ := permutation_triple_decomposition ρ⁻¹ scaled_chain_ratio_function fintype_index_injective fintype_index_bounded
  have a_le_t_minus_invR_times_J_with_Q : ∀ b : X → Fin 3 → ℕ, (∀ y, triple_complementary_flag (scaled_chain_ratio_function y) (b (ρ y)) (b y)) ↔ b = a := fun b => by
    rw [← a2, ρ.surjective.forall (p := fun y => triple_complementary_flag (scaled_chain_ratio_function (ρ⁻¹ y)) (b y) (b (ρ⁻¹ y)))]
    simp
  have ok := (a_le_t_minus_invR_times_J_with_Q a).2 rfl
  obtain rfl : cycle_ranking ρ = a := (a_le_t_minus_invR_times_J_with_Q _).1
    (Classical.epsilon_spec (p := fun a : X → Fin 3 → ℕ => ∀ y, triple_complementary_flag (scaled_chain_ratio_function y) (a (ρ y)) (a y)) ⟨a, ok⟩)
  have start : ∀ n y, cycle_ranking ρ y 1 = n → ∃ u, cycle_ranking ρ u 1 = 0 ∧ cycle_ranking ρ u 0 = cycle_ranking ρ y 0 ∧ ρ.SameCycle u y := fun n => by
    induction n with
    | zero => exact fun y h => ⟨y, h, rfl, .refl ..⟩
    | succ n ih =>
      intro y h
      have := ok y
      unfold triple_complementary_flag at this
      obtain ⟨u, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := ih (ρ y) (by omega)
      exact ⟨u, u1, by omega, witt_vector_generator_root_height_bounds_3_2.of_apply_right⟩
  refine ⟨a1, a_le_t_minus_invR_times_J_with_Q, fun y z h => ?_⟩
  obtain ⟨u, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := start _ y rfl
  obtain ⟨v, v1, v2, v3⟩ := start _ z rfl
  obtain rfl := a3 u v (by omega) (by omega)
  exact witt_vector_generator_root_height_bounds_3_2.symm.trans v3

omit [Fintype X] in
lemma composition_involutions_nonfixed {μ σ : X → X} (hμ : μ.Involutive) (h_mu_no_fixed : ∀ z, μ z ≠ z) (h_sigma_isometry : ∀ z, σ z ≠ z) (hσ : σ.Involutive)
    (n : ℕ) : ∀ z, (μ ∘ σ)^[n] z ≠ μ z := by
  induction n using Nat.twoStepInduction with
  | zero => exact fun z h => h_mu_no_fixed z h.symm
  | one => exact fun z h => h_sigma_isometry z (hμ.injective h)
  | more n ih _ =>
    intro z h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply] at h
    refine ih ((μ ∘ σ) z) (hσ.injective ?_)
    rw [hμ.injective h, Function.comp_apply, hμ, hσ]

def cycle_depth_indicator (μ σ : X → X) (z : X) : F := ite_one_zero (cycle_ranking (μ ∘ σ) z 0 < cycle_ranking (μ ∘ σ) (μ z) 0)

lemma cycle_depth_increment {μ σ : X → X} (hμ : μ.Involutive) (h_mu_no_fixed : ∀ z, μ z ≠ z) (hσ : σ.Involutive) (h_sigma_isometry : ∀ z, σ z ≠ z)
    (z : X) : cycle_depth_indicator μ σ (μ z) = cycle_depth_indicator μ σ z + 1 ∧ cycle_depth_indicator μ σ (σ z) = cycle_depth_indicator μ σ z + 1 := by
  obtain ⟨-, a2, a3⟩ := cycle_ranking_properties (hμ.toPerm * hσ.toPerm)
  have pre : ∀ y, cycle_ranking (μ ∘ σ) (μ (σ y)) 0 = cycle_ranking (μ ∘ σ) y 0 := fun y => ((a2 _).2 rfl y).1.symm
  have ne : cycle_ranking (μ ∘ σ) z 0 ≠ cycle_ranking (μ ∘ σ) (μ z) 0 := fun h => by
    obtain ⟨n, -, e⟩ := (a3 _ _ h).exists_pow_eq'
    exact composition_involutions_nonfixed hμ h_mu_no_fixed h_sigma_isometry hσ n z e
  have := pre (σ z)
  rw [hσ] at this
  simp only [cycle_depth_indicator, hμ z, pre, ← this]
  rcases ne.lt_or_gt with l | l <;> simp [l, l.not_gt, CharTwo.add_self_eq_zero]

lemma existence_of_witness_poly [Nonempty ι] {w e : ℕ} (he : e < 2 ^ w) {a b : (ι → F) → Fin 3 × Fin w → F} (ha : ∀ i, depends_on_single_coord (a · i))
    (hb : ∀ i, depends_on_single_coord (b · i)) : expressible_by_small_circuit_val (400 * (w + 1)) fun x =>
      ite_one_zero (triple_complementary_flag e (fun i => fin_function_fin_equiv_combinatorics fun t => b x (i, t)) fun i => fin_function_fin_equiv_combinatorics fun t => a x (i, t)) := by
  have v : depends_on_single_coord fun z : ι ⊕ Unit → F => z (.inr ()) := .block_to_move _
  have z : ∀ i : Fin w, depends_on_single_coord fun _ : ι ⊕ Unit → F => (0 : Fin w → F) i := fun _ => .const _
  have c : ∀ i : Fin w, depends_on_single_coord fun _ : ι ⊕ Unit → F => inv_fun_decode w e i := fun _ => .const _
  have A := fun i t => (ha (i, t)).multi_poly_index_map (κ := ι ⊕ Unit) Sum.inl
  have B := fun i t => (hb (i, t)).multi_poly_index_map (κ := ι ⊕ Unit) Sum.inl
  have test := complexity_if_then_else_circuit_complexity_encoding v (measurable_and (linear_combination_witness w (B 1) z (A 1) (.const 1)) (linear_combination_witness w (A 2) z (B 2) (.const 1)))
    (measurable_and (linear_combination_witness w c z (A 0) (.const 0)) (measurable_and (linear_combination_witness w z z (A 1) (.const 0)) (linear_combination_witness w z z (B 2) (.const 0))))
  simp only [ite_eq_conditional_conjunction] at test
  refine degree_monotone_circuit_complexity_encoding (measurable_exists_elim (measurable_and (measurable_and (linear_combination_witness w (B 0) z (A 0) (.const 0)) (decomposition_data_ball_containment_transcendence.h_sum_indicator_eq.lexicographic_order_comparison w (A 0) c (.const 0) v)) test)
    (fun x _ => ite_one_zero (fin_function_fin_equiv_combinatorics (fun t => a x (0, t)) < e)) fun x u => ?_) (by simp; omega)
  have z0 : fin_function_fin_equiv_combinatorics (0 : Fin w → F) = 0 := by simp [encode_eq_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, z0, encode_decode_roundtrip_combinatorics he, ZMod.val_zero, ZMod.val_one, add_zero, zero_ne_one, and_false,
    or_false, funext_iff, Unique.forall_iff, eq_one_iff_prop, triple_complementary_flag]
  eta_reduce
  generalize (fin_function_fin_equiv_combinatorics fun t => a x (0, t)) = a0, (fin_function_fin_equiv_combinatorics fun t => a x (1, t)) = a1, (fin_function_fin_equiv_combinatorics fun t => a x (2, t)) = a2,
    (fin_function_fin_equiv_combinatorics fun t => b x (0, t)) = index_three, (fin_function_fin_equiv_combinatorics fun t => b x (1, t)) = exponential_size_bound, (fin_function_fin_equiv_combinatorics fun t => b x (2, t)) = product_le_exponential, (u () = 1) = g
  clear test
  grind

lemma multivariate_polynomial_encoding_combinatorial_witness_bounds [Fintype coproduct_type] [Fintype has_unit_determinant_submatrix] {w : ℕ} (hX : card X < 2 ^ w) {T : (ι → F) → X → coproduct_type → F}
    {S : (ι → F) → X → has_unit_determinant_submatrix → F} {r r' o : (ι → F) → X → F} (hT : ∀ z k, depends_on_single_coord (T · z k)) (hS : ∀ z k, depends_on_single_coord (S · z k))
    (hr : ∀ z, depends_on_single_coord (r · z)) (hr' : ∀ z, depends_on_single_coord (r' · z)) (ho : ∀ z, depends_on_single_coord (o · z)) (μ σ : (ι → F) → X → X) :
    matroid_structure_entropy_decomposition_determinant_2 (fun x => omega_construction (T x) (r x) (μ x) ∧ omega_construction (S x) (r' x) (σ x))
      (20000 * card X * (card coproduct_type + card has_unit_determinant_submatrix + w + 1) * (w + 2) ^ 2) fun x => ∀ z, o x z = cycle_depth_indicator (μ x) (σ x) z := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨z₀⟩⟩
  · exact ⟨_, constant_one_is_low_complexity, fun x _ => by simp⟩
  have : Nonempty ι := ⟨(ho z₀).choose⟩
  let U := fun (n : Fin 3) (x : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) z i => x (.inr (n, z, i))
  have u : ∀ n z i, depends_on_single_coord (U n · z i) := fun _ _ _ => .block_to_move _
  have f1 := involution_witness_complexity_bound hX.le (fun z k => (hT z k).multi_poly_index_map Sum.inl) (fun z => (hr z).multi_poly_index_map Sum.inl) (u 0) (u 1)
    fun x => μ fun i => x (.inl i)
  have f2 := involution_witness_complexity_bound hX.le (fun z k => (hS z k).multi_poly_index_map Sum.inl) (fun z => (hr' z).multi_poly_index_map Sum.inl) (u 1) (u 2)
    fun x => σ fun i => x (.inl i)
  have parametric_hypotheses_imply_cardinality_bound := measurable_forall fun z => measurable_and (existence_of_witness_poly ((fintype_index_bounded z).trans hX) (u 0 z) (u 2 z))
    (decomposition_data_ball_containment_transcendence.h_sum_indicator_eq.lexicographic_order_comparison w (fun t => u 0 z (0, t)) (fun t => u 1 z (0, t)) (.const 0) ((ho z).multi_poly_index_map Sum.inl))
  refine (matroid_structure_entropy_decomposition_determinant_2.elim ((f1.mono le_rfl (fun _ h => h.1) fun _ _ => .rfl).ramsey_and ((f2.mono le_rfl (fun _ h => h.1.2)
    fun _ _ => .rfl).ramsey_and (matroid_structure_entropy_decomposition_determinant_2.of_fintype_sum parametric_hypotheses_imply_cardinality_bound fun _ _ => .rfl))) (fun x t => inv_fun_decode w (cycle_ranking (μ x ∘ σ x)
      (![t.2.1, μ x t.2.1, μ x (σ x t.2.1)] t.1) t.2.2.1) t.2.2.2) fun x b h => ?_).mono ?_ (fun _ h => h)
    fun _ _ => .rfl
  swap
  · simp only [Fintype.card_prod, Fintype.card_fin]
    generalize card X = n, card coproduct_type = k, card has_unit_determinant_submatrix = k'
    have a : n * (w + 1) * 1 ≤ n * (w + 1) * (w + 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    nlinarith [Nat.zero_le (n * w), Nat.zero_le (n * k * (w + 2) ^ 2), Nat.zero_le (n * k' * (w + 2) ^ 2),
      Nat.zero_le (n * w * (w + 2) ^ 2), Nat.zero_le (n * (w + 2) ^ 2)]
  obtain ⟨a1, a2, -⟩ := cycle_ranking_properties (Function.Involutive.toPerm _ h.1.involution_is_involutive_involution_properties * Function.Involutive.toPerm _ h.2.involution_is_involutive_involution_properties)
  have inv_fun_decode_roundtrip : ∀ y i, fin_function_fin_equiv_combinatorics (inv_fun_decode w (cycle_ranking (μ x ∘ σ x) y i)) = cycle_ranking (μ x ∘ σ x) y i := fun y i => encode_decode_roundtrip_combinatorics ((a1 y i).trans hX)
  simp only [U, Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, cycle_depth_indicator, eq_one_iff_prop]
  refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have e1 : ∀ z i, b (1, z, i) = b (0, μ x z, i) := fun z => congrFun (h1 z)
    have e2 : ∀ z i, b (2, z, i) = b (0, μ x (σ x z), i) := fun z i => (congrFun (h2 z) i).trans (e1 _ i)
    have e0 : ∀ z i, fin_function_fin_equiv_combinatorics (fun t => b (0, z, i, t)) = cycle_ranking (μ x ∘ σ x) z i := congrFun₂
      ((a2 fun z i => fin_function_fin_equiv_combinatorics fun t => b (0, z, i, t)).1 fun z => by
        have := (h3 z).1
        simp only [e2] at this
        exact this)
    refine ⟨funext fun ⟨n, z, i, t⟩ => ?_, fun z => by simpa only [e1, e0] using (h3 z).2⟩
    fin_cases n
    exacts [congrFun (encode_injective_circuit_complexity_encoding_2 (e0 z i)) t, (e1 ..).trans (congrFun (encode_injective_circuit_complexity_encoding_2 (e0 _ i)) t),
      (e2 ..).trans (congrFun (encode_injective_circuit_complexity_encoding_2 (e0 _ i)) t)]
  · subst h1
    refine ⟨fun _ => rfl, fun _ => rfl, fun z => ?_⟩
    simp only [Matrix.cons_val, inv_fun_decode_roundtrip]
    exact ⟨(a2 _).2 rfl z, h2 z⟩

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.galois_l_function
