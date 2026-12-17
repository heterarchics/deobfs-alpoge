import Proofs.hilbert_nullstellensatz_core
import Proofs.submodule_weight_bounds_2
import Proofs.witt_vector_rename_weight

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

namespace submodule_weight_bounds

section filtered_ring_structure_witt_verschiebung_filtration
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ}
  {S S' S'' Z : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)}

theorem monotone_submodule_weight_bounds (h : x ≤ y) : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y :=
  fun _ hQ => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h
theorem subadditive_submodule_weight_bounds : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ h _ h' => mem_set_mul_add_grade h h'
theorem power_bound_submodule_weight_bounds_2 (h : S ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (b : ℕ) : S ^ b ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using mem_set_mul_pow_grade (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans subadditive_submodule_weight_bounds
theorem power_bound_submodule_weight_bounds_3 (h : S ≤ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (b : ℕ) : S ^ b ≤ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using mem_set3_mul_pow_grade (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans (Submodule.mul_le.2 fun _ h _ h' => mem_set3_mul_add_grade h h')

theorem span_power (e f : ℕ) : (S * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) ^ e * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y ^ f ≤ S ^ e * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (e * x + f * y) := by
  rw [mul_pow, mul_assoc]
  exact mul_le_mul' le_rfl ((mul_le_mul' (power_bound_submodule_weight_bounds_2 le_rfl e) (power_bound_submodule_weight_bounds_2 le_rfl f)).trans subadditive_submodule_weight_bounds)

theorem three_term_max_bound {E b c : ℕ} (h : S ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y) (h' : S' ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y) (h'' : S'' ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y)
    (z₁ : S ^ E * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (E * x + (b + c : ℕ) * (y + x)) ≤ Z)
    (z₂ : S' ^ b * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (b * x + (E + c : ℕ) * (y + x)) ≤ Z)
    (z₃ : S'' ^ c * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (c * x + (E + b : ℕ) * (y + x)) ≤ Z) :
    ((S ⊔ S' ⊔ S'') * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) ^ (E + b + c) ≤ Z := by
  have w : ∀ {T : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)}, T ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y → T * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (y + x) :=
    fun hT => (mul_le_mul' hT le_rfl).trans subadditive_submodule_weight_bounds
  rw [Submodule.sup_mul, Submodule.sup_mul]
  refine (sup_ideal_power_bound (sup_le (w h) (w h')) (w h'') _ _).trans (sup_le ?_ ((span_power _ _).trans z₃))
  refine (mul_le_mul' (sup_ideal_power_bound (w h) (w h') _ _) le_rfl).trans ?_
  rw [Submodule.sup_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  exact sup_le ((span_power _ _).trans z₁) ((span_power _ _).trans z₂)
end filtered_ring_structure_witt_verschiebung_filtration

section multivariate_ideal_membership
variable {ι κ φ : Type} {p : ℕ} [Fact p.Prime] {n k : ℕ}
  {r : triplet_structure p κ (main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
  {U : ℕ → φ → main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) fun _ : ι => n}

theorem null_succ_decomposition_submodule_weight_bounds (j : ℕ) : null p _ n k r τ γ U (j + 1) = null p _ n k r τ γ U j ⊔ submodule_intersection_condition p n k r τ γ U j := rfl
theorem upper_bound_submodule_weight_bounds_2 (j : ℕ) : submodule_intersection_condition p n k r τ γ U j ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k := inf_le_left.trans inf_le_left
theorem null_upper_bound_submodule_weight_bounds (j : ℕ) : null p _ n k r τ γ U j ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k := by
  induction j with
  | zero => exact bot_le
  | succ j ih => rw [null_succ_decomposition_submodule_weight_bounds]; exact sup_le ih (upper_bound_submodule_weight_bounds_2 j)

theorem inductive_submodule_bound_submodule_weight_bounds (m : ℕ → ℕ) {Z : Submodule (probabilistic_independence_bounds.positive_valuation_set p) (main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) fun _ : ι => n)} (i : ℕ) (y : ℝ)
    (h : ∀ j < i, submodule_intersection_condition p n k r τ γ U j ^ m j *
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 ((1 + ∑ a ∈ Finset.range i, m a : ℕ) * (k : ℝ) + y) ≤ Z) :
    null p _ n k r τ γ U i ^ (1 + ∑ a ∈ Finset.range i, m a) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 y ≤ Z := by
  induction i generalizing y with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, pow_one]
    exact (Submodule.bot_mul _).le.trans bot_le
  | succ i ih =>
    rw [Finset.sum_range_succ, ← add_assoc] at h ⊢
    rw [null_succ_decomposition_submodule_weight_bounds]
    refine (mul_le_mul' (sup_ideal_power_bound (null_upper_bound_submodule_weight_bounds i) (upper_bound_submodule_weight_bounds_2 i) _ _) le_rfl).trans ?_
    rw [Submodule.sup_mul, mul_assoc, mul_assoc]
    refine sup_le ?_ ?_
    · refine (mul_le_mul' le_rfl ((mul_le_mul' (power_bound_submodule_weight_bounds_2 le_rfl _) le_rfl).trans subadditive_submodule_weight_bounds)).trans (ih _ fun j hj => ?_)
      refine le_trans (mul_le_mul' le_rfl (monotone_submodule_weight_bounds (le_of_eq ?_))) (h j (by omega))
      push_cast
      ring
    · refine le_trans (mul_le_mul' le_rfl (((mul_le_mul' (power_bound_submodule_weight_bounds_2 le_rfl _) le_rfl).trans subadditive_submodule_weight_bounds).trans
        (monotone_submodule_weight_bounds ?_))) (h i (by omega))
      have : (0 : ℝ) ≤ m i * k := by positivity
      push_cast
      linarith
end multivariate_ideal_membership

section evaluation_continuity_factorization
variable {L V : Type} [Fintype L] [DecidableEq L] (p : ℕ) [Fact p.Prime] (dep : L → ℕ) (N : ℝ) (y : V → L → ℤ)

def localization_at_prime_derivation_existence_localization (w : boolean_formula (move_type L V)) : Submodule (probabilistic_independence_bounds.positive_valuation_set p) (main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) dep) :=
  (submodule_from_lattice p dep N y w).map (forall_D_t_T_o_m_x_R p dep (probabilistic_independence_bounds.positive_valuation_set p) N).subtype
variable {p dep N y}
theorem mem_map_subtype_iff {w : boolean_formula (move_type L V)} {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) dep} : Q ∈ localization_at_prime_derivation_existence_localization p dep N y w ↔
    ∃ h : Q ∈ forall_D_t_T_o_m_x_R p dep (probabilistic_independence_bounds.positive_valuation_set p) N, (⟨Q, h⟩ : forall_D_t_T_o_m_x_R p dep (probabilistic_independence_bounds.positive_valuation_set p) N) ∈ submodule_from_lattice p dep N y w :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩
theorem map_subtype_sup (w w' : boolean_formula (move_type L V)) : localization_at_prime_derivation_existence_localization p dep N y (w ⊓ w') = localization_at_prime_derivation_existence_localization p dep N y w ⊔ localization_at_prime_derivation_existence_localization p dep N y w' :=
  Submodule.map_sup _ _ _
theorem mem_map_subtype_of_list {w : boolean_formula (move_type L V)} {l : List (boolean_formula (move_type L V))} {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) dep}
    (h : Q ∈ localization_at_prime_derivation_existence_localization p dep N y w) (hl : ∀ x ∈ l, Q ∈ localization_at_prime_derivation_existence_localization p dep N y x) : Q ∈ localization_at_prime_derivation_existence_localization p dep N y (.supList w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := mem_map_subtype_iff.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := mem_map_subtype_iff.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact mem_map_subtype_iff.2 ⟨h1, h2, h3⟩
end evaluation_continuity_factorization

section h_section_55
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem membership_transfer_equivalence {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) fun _ : ι => n} {x : ℝ} :
    pair_shift (κ := κ) (φ := φ) (s := s) p n Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) _ 1 x ↔ Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 x := by
  classical
  have h : ∀ l : ι, (fun _ : ι => n) l = node_weight_hilbert_nullstellensatz_core ι κ φ n s (Sum.inl l) := fun _ => rfl
  refine ⟨fun hQ => mem_closed_sublevel_iff.2 fun a ha => ?_, fun hQ => witt_filtration_valuation_bound.rename_preserves_weighted_degree h (ω := 1) hQ⟩
  have inj : Function.Injective (embed_bounded_vector (ι := ι) (κ := κ) (φ := φ) (s := s) n) := fun v w e => by
    have e' := congrArg Subtype.val e
    have e1 : (Sum.inl v.1.1 : structure_equiv_lift ι κ φ s) = Sum.inl w.1.1 := congrArg Prod.fst e'
    have e2 : (embed_bounded_vector (κ := κ) (φ := φ) (s := s) n v).1.2 = (embed_bounded_vector (κ := κ) (φ := φ) (s := s) n w).1.2 :=
      congrArg Prod.snd e'
    exact Subtype.ext (Prod.ext (Sum.inl.inj e1) e2)
  have := mem_closed_sublevel_iff.1 hQ (Finsupp.mapDomain (embed_bounded_vector n) a) (by
    rw [pair_shift, support_rename_of_injective inj]
    exact Finset.mem_image_of_mem _ ha)
  exact (witt_filtration_valuation_bound.ghost_map_domain_rename h 1 a).symm.trans_le this

theorem monotonicity_in_index_transcendence_size_parameter {i j : Fin s} (h : j ≤ i) (l : structure_equiv_lift ι κ φ s) : coefficients_small_mod_p (prefix_filter_set κ j) l ≤ coefficients_small_mod_p (prefix_filter_set κ i) l := by
  have sub : l ∈ prefix_filter_set (ι := ι) (φ := φ) κ j → l ∈ prefix_filter_set (ι := ι) (φ := φ) κ i := by
    simp only [prefix_filter_set, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases l with l | l | l | ⟨a, l⟩ | l
    exacts [id, id, id, fun h' => h'.trans h, id]
  unfold coefficients_small_mod_p
  split_ifs with h1 h2
  exacts [le_rfl, absurd (sub h1) h2, zero_le_one, le_rfl]

theorem monotone_bound_sequence {N : ℝ} {y : lifting_condition_teichmuller_lift_congruence ι s (majorant_bound_xkt ι n s k) → structure_equiv_lift ι κ φ s → ℤ} (x : index_data_structure ι φ s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) : localization_at_prime_derivation_existence_localization p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y (rule_kernel_hilbert_nullstellensatz_core κ n x j) ≤ localization_at_prime_derivation_existence_localization p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y (recursive_intersection κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [recursive_intersection, dif_pos j.2, map_subtype_sup]
    exact le_sup_right
  | succ i _ ih =>
    rw [recursive_intersection]
    split_ifs
    · rw [map_subtype_sup]
      exact le_sup_of_le_left ih
    · exact ih
end h_section_55

end submodule_weight_bounds
end bounded_height_framework.hilbert_nullstellensatz_core
