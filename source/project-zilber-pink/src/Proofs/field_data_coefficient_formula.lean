module
public import Proofs.degree_approximation_embedding
public import Proofs.zmod_approximation_lift

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois.approximation_embedding_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : field_data_structure_field_valuation_galois b c)

namespace field_data_projection_and_coefficient_formulas

abbrev field_data_tuple : Type :=
  ((k : Fin G.n) → uniform_ball D (G.modulus_exponent_shifted k)) × uniform_ball D G.B₀ × uniform_ball D G.has_sesquilinear_decomposition × (Fin G.N → uniform_ball D G.has_sesquilinear_decomposition × uniform_ball D G.B₀)

def proj (k : ℕ) (hk : k < G.n) : field_data_tuple G →+ uniform_ball D (G.modulus_exponent_shifted k) × low_part_type G k × high_part_type G k where
  toFun t := (t.1 ⟨k, hk⟩, fun a => t.1 a.1, (fun a => t.1 a.1, t.2.1, t.2.2.1))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem proj_surjective_valuation_transfer_and_sieve_constructions (k : ℕ) (hk : k < G.n) : Function.Surjective (proj G k hk) := by
  rintro ⟨x, f_i_nonzero, f1, z, r⟩
  refine ⟨(Function.update (fun i : Fin G.n => if h : (i : ℕ) < k then f_i_nonzero ⟨i, h⟩ else
    if h' : k < (i : ℕ) then f1 ⟨i, h'⟩ else 0) ⟨k, hk⟩ x, z, r, 0), ?_⟩
  simp only [proj, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.update_self]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · funext a
    have kernel_nonzero : a.1 ≠ ⟨k, hk⟩ := fun h => by have := a.2; rw [h] at this; simp at this
    simp [Function.update_of_ne kernel_nonzero, a.2]
  · funext a
    have kernel_nonzero : a.1 ≠ ⟨k, hk⟩ := fun h => by have := a.2; rw [h] at this; simp at this
    have h2 : ¬ ((a.1 : ℕ) < k) := by have := a.2; omega
    simp [Function.update_of_ne kernel_nonzero, h2, a.2]

theorem X_k_measurable {a : ℕ} (ha : a < G.n) : proper_analytic_action_data (G.X a) := by
  let f : field_data_tuple G →+ uniform_ball D (G.modulus_exponent_shifted a) :=
    { toFun := fun t => t.1 ⟨a, ha⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine G.equiv_extension_preserves_injectivity.comp (surjective_add_hom_is_measurable f fun x =>
    ⟨(Function.update (0 : (k : Fin G.n) → uniform_ball D (G.modulus_exponent_shifted k)) ⟨a, ha⟩ x, 0), ?_⟩)
  simp [f]

theorem R_is_good : proper_analytic_action_data G.R := by
  let f : field_data_tuple G →+ uniform_ball D G.has_sesquilinear_decomposition :=
    { toFun := fun t => t.2.2.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact G.equiv_extension_preserves_injectivity.comp (surjective_add_hom_is_measurable f fun x => ⟨(0, 0, x, 0), rfl⟩)

theorem coefficient_low_index_formula {k j : ℕ} (h : j < k) : G.conditional_generator k j = fun ω => inv_apply_2 b (G.X j ω) := by
  rw [field_data_structure_field_valuation_galois.conditional_generator, if_pos h]

theorem coefficient_high_index_formula {k j : ℕ} (h : ¬ j < k) : G.conditional_generator k j = G.tower_one_lower_bound j := by
  rw [field_data_structure_field_valuation_galois.conditional_generator, if_neg h]

theorem shifted_coefficient_low_index_formula (c₀ : ℤ) {k j : ℕ} (h : j < k) : G.piecewise_lift_or_scaled c₀ k j = fun ω => inv_apply_2 b (G.X j ω) := by
  rw [field_data_structure_field_valuation_galois.piecewise_lift_or_scaled, if_pos h]

theorem eq_small_for_k_lt_j (c₀ : ℤ) {k j : ℕ} (h : ¬ j < k) (h' : j ≠ G.n) :
    G.piecewise_lift_or_scaled c₀ k j = G.small (G.scaled_R_element c₀) j := by
  rw [field_data_structure_field_valuation_galois.piecewise_lift_or_scaled, if_neg h, if_neg h']

theorem at_n_eq_R (c₀ : ℤ) {k : ℕ} (h : ¬ G.n < k) : G.piecewise_lift_or_scaled c₀ k G.n = fun ω => inv_apply_2 b (G.R ω) := by
  rw [field_data_structure_field_valuation_galois.piecewise_lift_or_scaled, if_neg h, if_pos rfl]

theorem left_inl_generator_identity {k : ℕ} (a : Fin k) : low_poly G k (.inl a) = G.X a := by
  funext ω
  show basis_repr_to_zmod b (G.modulus_exponent_shifted a) (G.conditional_generator k a ω) = G.X a ω
  rw [coefficient_low_index_formula G a.2]
  exact coeff_reduction_divisor b _

theorem left_inl_shifted_generator_identity (c₀ : ℤ) {k : ℕ} (a : Fin k) : high_poly G c₀ k (.inl a) = G.X a := by
  funext ω
  show basis_repr_to_zmod b (G.modulus_exponent_shifted a) (G.piecewise_lift_or_scaled c₀ k a ω) = G.X a ω
  rw [shifted_coefficient_low_index_formula G c₀ a.2]
  exact coeff_reduction_divisor b _

theorem scaling_preserves_property_field_data_projection_and_coefficient_formulas {Γ : Type} {q : ℕ} {V : saturation_set → 𝓞 L} {Z : saturation_set → Γ} (h : measurable_wrt V Z) :
    measurable_wrt (fun ω => basis_repr_to_zmod b q (V ω)) Z :=
  fun ω ω' e => by simp only [h ω ω' e]

theorem scaling_exponent_congruence {q q' : ℕ} [NeZero q] [NeZero q'] (h : q = q') {V : saturation_set → 𝓞 L}
    (hV : proper_analytic_action_data (fun ω => basis_repr_to_zmod b q (V ω))) : proper_analytic_action_data (fun ω => basis_repr_to_zmod b q' (V ω)) := by
  subst h
  exact hV

theorem scaling_exponent_congruence_eval {q q' : ℕ} (h : q = q') (t : 𝓞 L) : inv_apply_2 b (basis_repr_to_zmod b q t) = inv_apply_2 b (basis_repr_to_zmod b q' t) := by
  subst h
  rfl

theorem high_index_satisfies_property {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k)) :
    measurable_wrt (G.conditional_generator k (k + 1 + j)) (high G k) := by
  have hj := j.2
  rw [coefficient_high_index_formula G (by omega)]
  intro ω ω' e
  refine G.k_is_admissible (by omega : k + 1 + (j : ℕ) ≤ G.n) ω ω' (Prod.ext (funext fun i => ?_) ?_)
  · exact congrFun (congrArg Prod.fst e) ⟨i.1, by have := i.2; omega⟩
  · exact congrArg Prod.fst (congrArg Prod.snd e)

theorem high_branch_bound (c₀ : ℤ) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k)) :
    measurable_wrt (G.piecewise_lift_or_scaled c₀ k (k + 1 + j)) (high G k) := by
  have hj := j.2
  by_cases ht : k + 1 + (j : ℕ) = G.n
  · rw [ht, at_n_eq_R G c₀ (by omega)]
    intro ω ω' e
    show inv_apply_2 b (G.R ω) = inv_apply_2 b (G.R ω')
    rw [show G.R ω = G.R ω' from congrArg Prod.snd (congrArg Prod.snd e)]
  · rw [eq_small_for_k_lt_j G c₀ (by omega) ht]
    intro ω ω' e
    refine G.small_is_measurable c₀ (by omega : k + 1 + (j : ℕ) ≤ G.n) ω ω' (Prod.ext (funext fun i => ?_) ?_)
    · exact congrFun (congrArg Prod.fst e) ⟨i.1, by have := i.2; omega⟩
    · exact (congrArg Prod.snd (congrArg Prod.snd e) : G.R ω = G.R ω')

theorem product_bound_positive : 0 < G.S * G.u * G.B₀ * G.has_sesquilinear_decomposition :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.prime_bound_positive)
    (Nat.pos_of_ne_zero (NeZero.ne _))

theorem le_product_field_data_projection_and_coefficient_formulas (i : ℕ) : G.modulus_exponent_shifted i ≤ G.S * G.u * G.B₀ * G.has_sesquilinear_decomposition := by
  have h1 : (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - i - 1)) ≤ (G.q₀ : ℕ) ^ (2 * G.e * G.n) * (G.q₀ : ℕ) ^ G.e := by
    rw [← pow_add]
    apply Nat.pow_le_pow_right G.q₀.2.pos
    have : 2 * G.e * (G.n - i - 1) ≤ 2 * G.e * G.n := Nat.mul_le_mul_left _ (by omega)
    omega
  show (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - i - 1)) * G.B₀ ≤
    (G.q₀ : ℕ) ^ (2 * G.e * G.n) * (G.q₀ : ℕ) ^ G.e * G.B₀ * G.has_sesquilinear_decomposition
  exact (Nat.mul_le_mul_right _ h1).trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _)))

theorem B0_le_product : G.B₀ * G.has_sesquilinear_decomposition ≤ G.S * G.u * G.B₀ * G.has_sesquilinear_decomposition := by
  have h1 : 1 ≤ G.S := pow_pos G.q₀.2.pos _
  have h2 : 1 ≤ G.u := pow_pos G.q₀.2.pos _
  calc G.B₀ * G.has_sesquilinear_decomposition = 1 * 1 * G.B₀ * G.has_sesquilinear_decomposition := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) le_rfl) le_rfl

theorem function_count_bound (p : Fin G.n → Prop) [DecidablePred p] :
    Fintype.card ((a : {i : Fin G.n // p i}) → uniform_ball D (G.modulus_exponent_shifted a.1)) ≤
      (G.S * G.u * G.B₀ * G.has_sesquilinear_decomposition) ^ (Fintype.card D * Fintype.card {i : Fin G.n // p i}) := by
  rw [Fintype.card_pi]
  calc ∏ a : {i : Fin G.n // p i}, Fintype.card (uniform_ball D (G.modulus_exponent_shifted a.1))
      ≤ ∏ _a : {i : Fin G.n // p i}, (G.S * G.u * G.B₀ * G.has_sesquilinear_decomposition) ^ Fintype.card D :=
        Finset.prod_le_prod' fun a _ => by
          rw [Fintype.card_fun, ZMod.card]
          exact Nat.pow_le_pow_left (le_product_field_data_projection_and_coefficient_formulas G _) _
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul]

theorem card_product_bound_field_data_projection_and_coefficient_formulas :
    Fintype.card (uniform_ball D G.B₀) * Fintype.card (uniform_ball D G.has_sesquilinear_decomposition) ≤ (G.S * G.u * G.B₀ * G.has_sesquilinear_decomposition) ^ Fintype.card D := by
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card, ← mul_pow]
  exact Nat.pow_le_pow_left (B0_le_product G) _

end field_data_projection_and_coefficient_formulas

theorem triple_decomposition {k : ℕ} (hk : k < G.n) : proper_analytic_action_data (fun ω => (G.X k ω, low G k ω, high G k ω)) :=
  G.equiv_extension_preserves_injectivity.comp (surjective_add_hom_is_measurable (field_data_projection_and_coefficient_formulas.proj G k hk) (field_data_projection_and_coefficient_formulas.proj_surjective_valuation_transfer_and_sieve_constructions G k hk))

theorem low_inl_bound {k : ℕ} (hk : k < G.n) (a : Fin k) : measurable_wrt (low_poly G k (.inl a)) (low G k) := by
  have ha := a.2
  rw [field_data_projection_and_coefficient_formulas.left_inl_generator_identity]
  intro ω ω' e
  exact congrFun e ⟨⟨a, by omega⟩, ha⟩

theorem low_inl_shifted_bound (c₀ : ℤ) {k : ℕ} (hk : k < G.n) (a : Fin k) :
    measurable_wrt (high_poly G c₀ k (.inl a)) (low G k) := by
  have ha := a.2
  rw [field_data_projection_and_coefficient_formulas.left_inl_shifted_generator_identity]
  intro ω ω' e
  exact congrFun e ⟨⟨a, by omega⟩, ha⟩

theorem high_inr_bound {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k)) : measurable_wrt (low_poly G k (.inr j)) (high G k) := by
  unfold low_poly
  exact field_data_projection_and_coefficient_formulas.scaling_preserves_property_field_data_projection_and_coefficient_formulas (field_data_projection_and_coefficient_formulas.high_index_satisfies_property G hk j)

theorem high_inr_shifted_bound (c₀ : ℤ) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k)) :
    measurable_wrt (high_poly G c₀ k (.inr j)) (high G k) := by
  unfold high_poly
  exact field_data_projection_and_coefficient_formulas.scaling_preserves_property_field_data_projection_and_coefficient_formulas (field_data_projection_and_coefficient_formulas.high_branch_bound G c₀ hk j)

theorem satisfies_approximation_embedding_construction_2 {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) : proper_analytic_action_data (low_poly G k γ) := by
  rcases γ with a | j
  · rw [field_data_projection_and_coefficient_formulas.left_inl_generator_identity]
    exact field_data_projection_and_coefficient_formulas.X_k_measurable G (by have := a.2; omega)
  · have hj := j.2
    show proper_analytic_action_data (fun ω => basis_repr_to_zmod b (G.M (k + 1 + j)) (G.conditional_generator k (k + 1 + j) ω))
    rw [field_data_projection_and_coefficient_formulas.coefficient_high_index_formula G (by omega)]
    exact G.m_k_valid_for_k_le_n (by omega)

theorem satisfies_approximation_embedding_construction_3 {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    proper_analytic_action_data (high_poly G c₀ k γ) := by
  rcases γ with a | j
  · rw [field_data_projection_and_coefficient_formulas.left_inl_shifted_generator_identity]
    exact field_data_projection_and_coefficient_formulas.X_k_measurable G (by have := a.2; omega)
  · have hj := j.2
    unfold high_poly
    by_cases ht : k + 1 + (j : ℕ) < G.n
    · refine field_data_projection_and_coefficient_formulas.scaling_exponent_congruence (q := G.modulus_exponent_shifted (k + 1 + j)) (by simp [index_to_degree_ext, property_R_monotone_with_params, ht]) ?_
      show proper_analytic_action_data (fun ω => basis_repr_to_zmod b (G.modulus_exponent_shifted (k + 1 + j)) (G.piecewise_lift_or_scaled c₀ k (k + 1 + j) ω))
      rw [field_data_projection_and_coefficient_formulas.eq_small_for_k_lt_j G c₀ (by omega) (by omega)]
      exact G.small_term_valid_approx hc ht
    · have hn : k + 1 + (j : ℕ) = G.n := by omega
      refine field_data_projection_and_coefficient_formulas.scaling_exponent_congruence (q :=           G.has_sesquilinear_decomposition) (by simp [index_to_degree_ext, property_R_monotone_with_params, ht]) ?_
      show proper_analytic_action_data (fun ω => basis_repr_to_zmod b G.has_sesquilinear_decomposition (G.piecewise_lift_or_scaled c₀ k (k + 1 + j) ω))
      rw [hn, field_data_projection_and_coefficient_formulas.at_n_eq_R G c₀ (by       omega)]
      simp only [coeff_reduction_divisor]
      exact field_data_projection_and_coefficient_formulas.R_is_good G

theorem poly_inl_inr_degree_eq {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    (fun ω => inv_apply_2 b (low_poly G k γ ω)) = G.conditional_generator k (property_R_monotone_with_params G k γ) := by
  rcases γ with a | j
  · funext ω
    show inv_apply_2 b (basis_repr_to_zmod b (G.modulus_exponent_shifted a) (G.conditional_generator k a ω)) = G.conditional_generator k a ω
    rw [field_data_projection_and_coefficient_formulas.coefficient_low_index_formula G a.2]
    exact congrArg (inv_apply_2 b) (coeff_reduction_divisor b _)
  · have hj := j.2
    show (fun ω => inv_apply_2 b (basis_repr_to_zmod b (G.M (k + 1 + j)) (G.conditional_generator k (k + 1 + j) ω))) = G.conditional_generator k (k + 1 + j)
    rw [field_data_projection_and_coefficient_formulas.coefficient_high_index_formula G (by omega)]
    exact G.proj_k (by omega)

theorem sum_elim_eq {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    (fun ω => inv_apply_2 b (high_poly G c₀ k γ ω)) = G.piecewise_lift_or_scaled c₀ k (property_R_monotone_with_params G k γ) := by
  rcases γ with a | j
  · funext ω
    show inv_apply_2 b (basis_repr_to_zmod b (G.modulus_exponent_shifted a) (G.piecewise_lift_or_scaled c₀ k a ω)) = G.piecewise_lift_or_scaled c₀ k a ω
    rw [field_data_projection_and_coefficient_formulas.shifted_coefficient_low_index_formula G c₀ a.2]
    exact congrArg (inv_apply_2 b) (coeff_reduction_divisor b _)
  · have hj := j.2
    funext ω
    show inv_apply_2 b (basis_repr_to_zmod b (index_to_degree_ext G k (.inr j)) (G.piecewise_lift_or_scaled c₀ k (k + 1 + j) ω)) = G.piecewise_lift_or_scaled c₀ k (k + 1 + j) ω
    by_cases ht : k + 1 + (j : ℕ) < G.n
    · rw [field_data_projection_and_coefficient_formulas.scaling_exponent_congruence_eval (q' := G.modulus_exponent_shifted (k + 1 + j)) (by simp [index_to_degree_ext, ht]),
        field_data_projection_and_coefficient_formulas.eq_small_for_k_lt_j G c₀ (by omega) (by omega)]
      exact congrFun (G.proj_small_term hc ht) ω
    · have hn : k + 1 + (j : ℕ) = G.n := by omega
      rw [field_data_projection_and_coefficient_formulas.scaling_exponent_congruence_eval (q' := G.has_sesquilinear_decomposition)  (by simp [index_to_degree_ext, ht]), hn,
        field_data_projection_and_coefficient_formulas.at_n_eq_R G c₀ (by omega)]
      exact congrArg (inv_apply_2 b) (coeff_reduction_divisor b (G.R ω))

theorem cardinality_bound_approximation_embedding_construction (k : ℕ) :
    Fintype.card (low_part_type G k) ≤ (G.S * G.u * G.B₀ * G.has_sesquilinear_decomposition) ^ (Fintype.card D * (G.n + 1)) := by
  have hc : Fintype.card {i : Fin G.n // (i : ℕ) < k} ≤ G.n := (Fintype.card_subtype_le _).trans (by simp)
  exact (field_data_projection_and_coefficient_formulas.function_count_bound G (fun i => (i : ℕ) < k)).trans
    (Nat.pow_le_pow_right (field_data_projection_and_coefficient_formulas.product_bound_positive G) (Nat.mul_le_mul_left _ (hc.trans (Nat.le_succ _))))

theorem card_fiber_bound (k : ℕ) :
    Fintype.card (high_part_type G k) ≤ (G.S * G.u * G.B₀ * G.has_sesquilinear_decomposition) ^ (Fintype.card D * (G.n + 1)) := by
  have hA := field_data_projection_and_coefficient_formulas.function_count_bound G (fun i => k < (i : ℕ))
  have hc : Fintype.card {i : Fin G.n // k < (i : ℕ)} ≤ G.n := (Fintype.card_subtype_le _).trans (by simp)
  rw [Fintype.card_prod, Fintype.card_prod]
  calc _ ≤ (G.S * G.u * G.B₀ * G.has_sesquilinear_decomposition) ^ (Fintype.card D * Fintype.card {i : Fin G.n // k < (i : ℕ)}) *
        (G.S * G.u * G.B₀ * G.has_sesquilinear_decomposition) ^ Fintype.card D := Nat.mul_le_mul hA (field_data_projection_and_coefficient_formulas.card_product_bound_field_data_projection_and_coefficient_formulas G)
    _ = (G.S * G.u * G.B₀ * G.has_sesquilinear_decomposition) ^ (Fintype.card D * (Fintype.card {i : Fin G.n // k < (i : ℕ)} + 1)) := by
        rw [← pow_add, mul_add, mul_one]
    _ ≤ _ := Nat.pow_le_pow_right (field_data_projection_and_coefficient_formulas.product_bound_positive G) (Nat.mul_le_mul_left _ (by omega))

end additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois.approximation_embedding_construction
