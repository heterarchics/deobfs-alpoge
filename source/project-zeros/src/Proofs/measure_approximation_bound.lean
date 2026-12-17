module
public import Proofs.field_valuation_data
public import Proofs.basis_lift_round_trip
public import Proofs.field_generator_existence
public import Proofs.house_product_bound
public import Proofs.ideal_lattice_representative
public import Proofs.quotient_map_shear
public import Proofs.uniform_random_predicate
public import Proofs.translation_invariant_measure
public import Proofs.measure_lift_carry_bounds
public import Proofs.field_encoding_injectivity

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

namespace basis_representation_round_trip

theorem outer_measure_subadditivity_finite_independence_outer_measure {ι : Type} (s : Finset ι) (A : ι → product_finite_type → Prop) :
    probability_x (fun ω => ∃ k ∈ s, A k ω) ≤ ∑ k ∈ s, probability_x (A k) := by
  unfold probability_x
  have h : {ω | ∃ k ∈ s, A k ω} = ⋃ k ∈ s, {ω | A k ω} := by
    ext ω
    simp
  rw [h]
  exact MeasureTheory.measureReal_biUnion_finset_le _ _

theorem loc_composed_with_map {Γ Δ : Type} {V : product_finite_type → Γ} (hV : Loc V) (f : Γ → Δ) : Loc fun ω => f (V ω) := by
  obtain ⟨I, hI⟩ := hV
  exact ⟨I, fun x y h => congrArg f (hI h)⟩

end basis_representation_round_trip

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace field_data_structure_field_valuation_galois
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : field_data_structure_field_valuation_galois b c)

theorem flat_measure_construction {N₀ : ℕ} [NeZero N₀] (hN₀ : Nat.Coprime N₀ G.q₀) {A : ℝ} (hA : 0 ≤ A)
    (hnorm : (Ideal.absNorm (Ideal.span {G.reversed_polynomial_eval, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card D) :
    ∃ (g : ℕ → equiv_relabeling_as_monodromy_matrix) (Y : ℕ → product_finite_type → vec_mod_q D N₀),
      (∀ j < G.N, (∀ k < G.n, loc_action (g j) (G.X k) = fun ω => add_basis_repr_to_zmod b (G.X k ω) (G.weighted_sum_motive k * lift_vec_to_O b (G.sign_order_encard_bounds j ω))) ∧
        loc_action (g j) G.Z = G.polynomial_closure j) ∧
      uniform_random_variable (fun ω (j : Fin G.N) => Y j ω) ∧
      ∀ j < G.N, probability_x (fun ω => loc_action (g j) (fun ω => basis_repr_to_zmod b N₀ (G.lambda_at_least_100 0 ω)) ω ≠ Y j ω) ≤
        (G.n : ℝ) / G.u + G.N * c ^ 2 * A * N₀ / G.M 0 := by
  have hg : ∀ j : ℕ, ∃ g : equiv_relabeling_as_monodromy_matrix, j < G.N →
      (∀ k < G.n, loc_action g (G.X k) = fun ω => add_basis_repr_to_zmod b (G.X k ω) (G.weighted_sum_motive k * lift_vec_to_O b (G.sign_order_encard_bounds j ω))) ∧
        loc_action g G.Z = G.polynomial_closure j := by
    intro j
    by_cases hj : j < G.N
    · obtain ⟨g, hg⟩ := basis_representation_round_trip.field_generator_existence G hj
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hj⟩
  choose g hg using hg
  obtain ⟨rep, hrep⟩ := basis_representation_round_trip.ideal_lattice_representative_existence G hN₀ hA hnorm
  have hc1 : (1 : ℝ) ≤ c := G.law.one_le
  have hermitian_matrix_eq : (0 : ℝ) ≤ c * A * N₀ := by positivity
  set B : ℕ := ⌊c * A * N₀⌋₊ with b_def
  have h_eval_membership : ∀ r, basis_repr_max_nat_abs b (rep r) ≤ B := fun r => Nat.le_floor (hrep r).2.2
  set T : product_finite_type → (Fin G.N → vec_mod_q D (G.M 0)) := fun ω j => basis_representation_round_trip.top G j ω with hT
  have hloc : Loc T := by
    choose I hI using fun j : Fin G.N => (basis_representation_round_trip.top_level_predicate_holds G j.2).1
    refine ⟨Finset.univ.biUnion I, fun x y h => funext fun j => hI j fun i hi => h i ?_⟩
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_coe.1 hi⟩)
  set κ : (Fin G.N → vec_mod_q D (G.M 0)) → (Fin G.N → vec_mod_q D N₀) := fun a j => basis_repr_to_zmod b N₀ (lift_vec_to_O b (a j)) with hκ
  set τ : ℝ := G.N * (Fintype.card D * B / G.M 0) with tau_def_proof
  set t : (Fin G.N → vec_mod_q D N₀) → (Fin G.N → vec_mod_q D (G.M 0)) := fun i j => basis_repr_to_zmod b (G.M 0) (rep (i j)) with t_def
  have h_discrepancy_bound : ∀ (j : Fin G.N) (x : 𝓞 L), basis_repr_max_nat_abs b x ≤ B →
      probability_x (fun ω => lift_vec_to_O b (add_basis_repr_to_zmod b (basis_representation_round_trip.top G j ω) x) ≠ lift_vec_to_O b (basis_representation_round_trip.top G j ω) + x) ≤
        Fintype.card D * B / G.M 0 := by
    intro j x hx
    have hU := basis_representation_round_trip.top_level_predicate_holds G j.2
    have hi : Indep (basis_representation_round_trip.top G j) (fun _ : product_finite_type => x) :=
      (modular_update_probability.indep_trivial hU.1).mono (fun _ _ h => h) (fun _ _ _ => rfl)
    exact lift_carry_failure_bound b hU hi (fun _ => hx)
  have hinv : ∀ (i : Fin G.N → vec_mod_q D N₀) (S : Set ((Fin G.N → vec_mod_q D (G.M 0)) × Unit)),
      probability_x (fun ω => (T ω, ()) ∈ S) = probability_x (fun ω => (((T ω, ()) : _ × Unit).1 + t i, ((T ω, ()) : _ × Unit).2) ∈ S) :=
    fun i S => basis_representation_round_trip.measure_invariance_under_lattice_shift G (t := fun j => rep (i j)) (fun j => (hrep _).1) {a | (a, ()) ∈ S}
  have nonzero_on_nonempty : ∀ i : Fin G.N → vec_mod_q D N₀,
      probability_x (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠ κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i) ≤ τ := by
    intro i
    have h1 : probability_x (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠ κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i) ≤
        probability_x (fun ω => ∃ j ∈ (Finset.univ : Finset (Fin G.N)),
          lift_vec_to_O b (add_basis_repr_to_zmod b (basis_representation_round_trip.top G j ω) (rep (i j))) ≠ lift_vec_to_O b (basis_representation_round_trip.top G j ω) + rep (i j)) := by
      refine modular_update_probability.entropy_monotone_in_event fun ω kernel_nonzero_2 => ?_
      by_contra hno
      push_neg at hno
      apply kernel_nonzero_2
      funext j
      show basis_repr_to_zmod b N₀ (lift_vec_to_O b (add_basis_repr_to_zmod b (basis_representation_round_trip.top G j ω) (rep (i j)))) =
        basis_repr_to_zmod b N₀ (lift_vec_to_O b (basis_representation_round_trip.top G j ω)) + i j
      rw [hno j (Finset.mem_univ _), encode_additive, (hrep _).2.1]
    refine h1.trans ((basis_representation_round_trip.outer_measure_subadditivity_finite_independence_outer_measure _ _).trans ?_)
    calc ∑ j ∈ (Finset.univ : Finset (Fin G.N)), probability_x (fun ω =>
          lift_vec_to_O b (add_basis_repr_to_zmod b (basis_representation_round_trip.top G j ω) (rep (i j))) ≠ lift_vec_to_O b (basis_representation_round_trip.top G j ω) + rep (i j))
        ≤ ∑ _j ∈ (Finset.univ : Finset (Fin G.N)), (Fintype.card D * B / G.M 0 : ℝ) :=
          Finset.sum_le_sum fun j _ => h_discrepancy_bound j _ (h_eval_membership _)
      _ = τ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hτ : (∑ i, probability_x (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠
      κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i)) / Fintype.card (Fin G.N → vec_mod_q D N₀) ≤ τ := by
    have hpos : (0 : ℝ) < Fintype.card (Fin G.N → vec_mod_q D N₀) := by exact_mod_cast Fintype.card_pos
    rw [div_le_iff₀ hpos]
    calc (∑ i, probability_x (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠
          κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i))
        ≤ ∑ _i : Fin G.N → vec_mod_q D N₀, τ := Finset.sum_le_sum fun i _ => nonzero_on_nonempty i
      _ = τ * Fintype.card (Fin G.N → vec_mod_q D N₀) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have aeval_homogeneous_scaling_span_integrality_transcendence := translation_invariant_measure_approximation (fun ω => (T ω, ())) (basis_representation_round_trip.loc_composed_with_map hloc fun a => (a, ())) t hinv κ
    (Equiv.refl _) hτ
  obtain ⟨E, hE, -, h_proper_analytic_38⟩ := modular_update_probability.exists_independent_complement_rename (Z := fun _ : product_finite_type => ()) (V := fun ω => κ (T ω))
    (modular_update_probability.loc_const ()) (basis_representation_round_trip.loc_composed_with_map hloc κ) (τ := τ) (by
      intro S
      have h := le_trans (le_abs_self _) (aeval_homogeneous_scaling_span_integrality_transcendence {p | (p.2, p.1) ∈ S})
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
      have e1 : probability_x (fun ω => ((), κ (T ω)) ∈ S) =
          probability_x (fun ω => (κ ((T ω, ()) : _ × Unit).1, ((T ω, ()) : _ × Unit).2) ∈ {p | (p.2, p.1) ∈ S}) := rfl
      have e2 : (∑ x : Fin G.N → vec_mod_q D N₀, probability_x (fun ω => ((), x) ∈ S)) =
          ∑ x : Fin G.N → vec_mod_q D N₀, probability_x (fun ω => (x, ((T ω, ()) : _ × Unit).2) ∈ {p | (p.2, p.1) ∈ S}) := rfl
      rw [e1, e2]
      linarith)
  refine ⟨g, fun j ω => if h : j < G.N then E ω ⟨j, h⟩ else 0, fun j hj => hg j hj, ?_, ?_⟩
  · convert hE using 1
    funext ω j
    simp only [dif_pos j.2]
  · intro j hj
    have hbound : probability_x (fun ω => loc_action (g j) (fun ω => basis_repr_to_zmod b N₀ (G.lambda_at_least_100 0 ω)) ω ≠
        (if h : j < G.N then E ω ⟨j, h⟩ else 0)) ≤
        probability_x (fun ω => ∃ k ∈ Finset.range G.n, lift_vec_to_O b (add_basis_repr_to_zmod b (G.X k ω) (G.weighted_sum_motive k * lift_vec_to_O b (G.sign_order_encard_bounds j ω))) ≠
          lift_vec_to_O b (G.X k ω) + G.weighted_sum_motive k * lift_vec_to_O b (G.sign_order_encard_bounds j ω)) + probability_x (fun ω => E ω ≠ κ (T ω)) := by
      refine modular_update_probability.measure_subadditivity_union fun ω hW hC => ?_
      push_neg at hW hC
      rw [dif_pos hj, hC]
      have hX : ∀ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * lift_vec_to_O b (G.X k ((g j).1.symm ω)) =
          (G.s : 𝓞 L) ^ k * lift_vec_to_O b (G.X k ω) + (G.s : 𝓞 L) ^ k * G.weighted_sum_motive k * lift_vec_to_O b (G.sign_order_encard_bounds j ω) := by
        intro k hk
        have h1 : G.X k ((g j).1.symm ω) = add_basis_repr_to_zmod b (G.X k ω) (G.weighted_sum_motive k * lift_vec_to_O b (G.sign_order_encard_bounds j ω)) :=
          congrFun ((hg j hj).1 k (Finset.mem_range.1 hk)) ω
        rw [h1, hW k hk]
        ring
      have one_point_weighted_sum_probabilistic_independence_bounds : G.Z ((g j).1.symm ω) = G.polynomial_closure j ω := congrFun (hg j hj).2 ω
      have hsum : basis_representation_round_trip.lam G ((g j).1.symm ω) + (G.S : 𝓞 L) * lift_vec_to_O b (G.Z ((g j).1.symm ω)) =
          basis_representation_round_trip.lam G ω + G.reversed_polynomial_eval * lift_vec_to_O b (G.sign_order_encard_bounds j ω) + (G.S : 𝓞 L) * lift_vec_to_O b (G.polynomial_closure j ω) := by
        unfold basis_representation_round_trip.lam
        rw [Finset.sum_congr rfl hX, Finset.sum_add_distrib, one_point_weighted_sum_probabilistic_independence_bounds]
        unfold field_data_structure_field_valuation_galois.reversed_polynomial_eval
        rw [Finset.sum_mul]
      rw [not_ne_iff]
      show basis_repr_to_zmod b N₀ (G.lambda_at_least_100 0 ((g j).1.symm ω)) = basis_repr_to_zmod b N₀ (lift_vec_to_O b (basis_representation_round_trip.top G j ω))
      rw [basis_representation_round_trip.g_function_zero_case G, hsum]
      rfl
    refine hbound.trans (add_le_add ?_ ?_)
    · refine (basis_representation_round_trip.outer_measure_subadditivity_finite_independence_outer_measure _ _).trans ?_
      calc ∑ k ∈ Finset.range G.n, probability_x (fun ω => lift_vec_to_O b (add_basis_repr_to_zmod b (G.X k ω) (G.weighted_sum_motive k * lift_vec_to_O b (G.sign_order_encard_bounds j ω))) ≠
            lift_vec_to_O b (G.X k ω) + G.weighted_sum_motive k * lift_vec_to_O b (G.sign_order_encard_bounds j ω))
          ≤ ∑ _k ∈ Finset.range G.n, 1 / (G.u : ℝ) :=
            Finset.sum_le_sum fun k hk => basis_representation_round_trip.measure_nonadditivity_bound G hj (Finset.mem_range.1 hk)
        _ = (G.n : ℝ) / G.u := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    · refine h_proper_analytic_38.trans ?_
      have hM : (0 : ℝ) < (G.M 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (G.M 0))
      have hd : (Fintype.card D : ℝ) ≤ c := G.law.card_le
      have hB : (B : ℝ) ≤ c * A * N₀ := Nat.floor_le hermitian_matrix_eq
      have d_le_b : (Fintype.card D : ℝ) * B ≤ c ^ 2 * A * N₀ := by
        calc (Fintype.card D : ℝ) * B ≤ c * (c * A * N₀) :=
              mul_le_mul hd hB (Nat.cast_nonneg _) (by linarith)
          _ = c ^ 2 * A * N₀ := by ring
      calc τ = G.N * ((Fintype.card D : ℝ) * B) / G.M 0 := by rw [tau_def_proof]; ring
        _ ≤ G.N * (c ^ 2 * A * N₀) / G.M 0 := by gcongr
        _ = G.N * c ^ 2 * A * N₀ / G.M 0 := by ring

end field_data_structure_field_valuation_galois
end additive_combinatorics_sieve.Field
