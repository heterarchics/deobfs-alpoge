import Proofs.tower_equidistribution_conjectures
import Proofs.graded_ideal_lift
import Proofs.weight_decomposition_poly
import Proofs.idempotent_pi_interaction

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.finite_strict_complete_distance entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_2
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (alg_closure_zmod_p_unitary_approximation_setup growth_parameters finset_sum_zf orthogonal_idempotent_decomposition_unitary_approximation_setup intertwining_operator_data main_structure_unitary_approximation_setup sieve_parameter_conditions residue_field_eval alg_hom_rename)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.idempotent_annihilator (idempotent_empty_set_is_zero idempotent_product_nonzero_under_phi idempotent_product_zero_under_phi
  vanishing_on_all_pi_implies_zero monotone_annihilator_subset annihilator_submodule_idempotent_annihilator commute_elements_in_specialization weight_equal_if_singleton_weights_equal)
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions (grid_index_type tree_node_tree_pullback_submodule computable_with_exp_bound int_to_witt_vector weighted_finsupp_weight_graded_ideal_witt_constructions weighted_sum_sieve_parameters_and_approximation indicator_function_graded_ideal_witt_constructions Lift chart_scheme span_of_frobenius_family level_weight val)

section is_enlarged_section
variable {K : Type} [Field K] {N : finite_strict_complete_distance.{0} K} {B : Type}

private def divide_by_prime_power (p D : ℕ) (d : B → ℕ) : B → ℕ := fun β => d β / p ^ D

private theorem divide_by_prime_power_add_smul {p : ℕ} (hp : 0 < p) (D : ℕ) (d s : B → ℕ) :
    divide_by_prime_power p D (d + p ^ D • s) = divide_by_prime_power p D d + s :=
  funext fun β => by
    simp only [divide_by_prime_power, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact Nat.add_mul_div_left _ _ (pow_pos hp D)

open Classical in
private theorem map_domain_sum_restriction (p : ℕ) (G : orthogonal_idempotent_decomposition_unitary_approximation_setup N (B → ℕ)) (D : ℕ) (H : Set (B → ℕ)) :
    ((Finsupp.mapDomain (divide_by_prime_power p D) G.π).sum fun t f => if t ∈ H then f else 0) =
      G.probability_x (divide_by_prime_power p D ⁻¹' H) := by
  rw [Finsupp.sum_mapDomain_index (h := fun t f => if t ∈ H then f else 0) (fun _ => by simp)
    fun _ _ _ => by split_ifs <;> simp]
  rfl

open Classical in
private theorem finsupp_singleton_sum {α M : Type} [AddCommMonoid M] (v : α →₀ M) (a : α) :
    (v.sum fun i f => if i ∈ ({a} : Set α) then f else 0) = v a := by
  rw [Finsupp.sum, Finset.sum_eq_single a]
  · simp
  · exact fun j _ hj => by simp [hj]
  · exact fun ha => by simp [Finsupp.notMem_support_iff.1 ha]

private theorem map_domain_single_element (p : ℕ) (G : orthogonal_idempotent_decomposition_unitary_approximation_setup N (B → ℕ)) (D : ℕ) (t : B → ℕ) :
    Finsupp.mapDomain (divide_by_prime_power p D) G.π t = G.probability_x (divide_by_prime_power p D ⁻¹' {t}) := by
  rw [← map_domain_sum_restriction]
  classical
  convert (finsupp_singleton_sum _ t).symm

private def scaled_finsupp_structure (p : ℕ) (G : orthogonal_idempotent_decomposition_unitary_approximation_setup N (B → ℕ)) (D : ℕ) : orthogonal_idempotent_decomposition_unitary_approximation_setup N (B → ℕ) where
  π := Finsupp.mapDomain (divide_by_prime_power p D) G.π
  idem t := by rw [map_domain_single_element, G.indicator_mul_inter, Set.inter_self]
  greedy_orthogonal_outside t t' h := by
    rw [map_domain_single_element, map_domain_single_element, G.indicator_mul_inter, ← Set.preimage_inter,
      (Set.singleton_inter_eq_empty (a := t) (s := {t'})).2 (by simpa using h), Set.preimage_empty,
      idempotent_empty_set_is_zero]
  total := by
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
    exact G.total

private theorem scaled_pi_single_element (p : ℕ) (G : orthogonal_idempotent_decomposition_unitary_approximation_setup N (B → ℕ)) (D : ℕ) (t : B → ℕ) :
    (scaled_finsupp_structure p G D).π t = G.probability_x (divide_by_prime_power p D ⁻¹' {t}) :=
  map_domain_single_element p G D t

private theorem scaled_preimage (p : ℕ) (G : orthogonal_idempotent_decomposition_unitary_approximation_setup N (B → ℕ)) (D : ℕ) (H : Set (B → ℕ)) :
    (scaled_finsupp_structure p G D).sub_2 H = G.sub_2 (divide_by_prime_power p D ⁻¹' H) := by
  change Sub.map_algEndo ((scaled_finsupp_structure p G D).probability_x H) ⊤ = Sub.map_algEndo (G.probability_x _) ⊤
  rw [← map_domain_sum_restriction]
  rfl

private theorem sub_module_index_bound {ι : Type} {G : orthogonal_idempotent_decomposition_unitary_approximation_setup N ι} {S : N.Sub Unit} (h : G.filtration_data_structure_module_map_teichmuller S)
    (s : Set ι) : S.map_algEndo (G.probability_x s) ≤ S := by
  classical
  unfold orthogonal_idempotent_decomposition_unitary_approximation_setup.probability_x Finsupp.sum
  refine Finset.sum_induction _ (fun f => S.map_algEndo f ≤ S)
    (fun f g hf hg => (Sub.map_algEndo_add_le f g S).trans (sup_le hf hg))
    ((Sub.map_algEndo_zero S).trans_le bot_le)
    fun i _ => ?_
  dsimp only
  split_ifs
  · exact h i
  · exact (Sub.map_algEndo_zero S).trans_le bot_le

private theorem scaled_preserves_power_of_two_bounds_3 {p D : ℕ} {G : orthogonal_idempotent_decomposition_unitary_approximation_setup N (B → ℕ)} {S : N.Sub Unit} (h : G.filtration_data_structure_module_map_teichmuller S) :
    (scaled_finsupp_structure p G D).filtration_data_structure_module_map_teichmuller S :=
  fun t => by rw [scaled_pi_single_element]; exact sub_module_index_bound h _

private theorem commutation_under_truncation {p : ℕ} (hp : 0 < p) {G : orthogonal_idempotent_decomposition_unitary_approximation_setup N (B → ℕ)} {D : ℕ} {f : N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra}
    {s : B → ℕ} (h : ∀ d, f * G.π d = G.π (d + p ^ D • s) * f) (t : B → ℕ) :
    f * (scaled_finsupp_structure p G D).π t = (scaled_finsupp_structure p G D).π (t + s) * f := by
  rw [scaled_pi_single_element, scaled_pi_single_element]
  set A := divide_by_prime_power p D ⁻¹' {t}
  have mem : ∀ d, d + p ^ D • s ∈ divide_by_prime_power p D ⁻¹' {t + s} ↔ d ∈ A := fun d => by
    simp only [A, Set.mem_preimage, Set.mem_singleton_iff, divide_by_prime_power_add_smul hp]
    exact add_left_inj s
  have split : G.probability_x A + G.probability_x Aᶜ = 1 := by
    rw [← G.indicator_disjoint_union disjoint_compl_right, Set.union_compl_self, G.indicator_univ_2]
  calc f * G.probability_x A = G.probability_x (divide_by_prime_power p D ⁻¹' {t + s}) * f * G.probability_x A :=
        (idempotent_product_nonzero_under_phi G h fun d hd => (mem d).2 hd).symm
    _ = G.probability_x (divide_by_prime_power p D ⁻¹' {t + s}) * f * (G.probability_x A + G.probability_x Aᶜ) := by
        rw [mul_add, idempotent_product_zero_under_phi (s := Aᶜ) G h
          fun d (hd : d ∈ Aᶜ) hd' => hd ((mem d).1 hd'), add_zero]
    _ = _ := by rw [split, mul_one]
end is_enlarged_section

section Action
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Finite ι] [DecidableEq ι] {dep : ι → ℕ}

omit [Finite ι] [DecidableEq ι] in
private theorem two_function_bound_difference (D : ℕ) (d : tree_node_tree_pullback_submodule dep → ℕ) (β : tree_node_tree_pullback_submodule dep) :
    normalized_monomial_degree p (divide_by_prime_power p D d) β ≤ module_map_teichmuller.unitary_approximation_setup.height_data_distance p (alg_hom_rename dep) D d β ∧
      module_map_teichmuller.unitary_approximation_setup.height_data_distance p (alg_hom_rename dep) D d β ≤ normalized_monomial_degree p (divide_by_prime_power p D d) β + 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 hp) D
  have hk : (1 : ℝ) ≤ (p : ℝ) ^ β.1.2 := one_le_pow₀ (by exact_mod_cast hp)
  have transition_matrix_existence : (0 : ℝ) < (p : ℝ) ^ β.1.2 := by linarith
  have e : module_map_teichmuller.unitary_approximation_setup.height_data_distance p (alg_hom_rename dep) D d β = d β / (p : ℝ) ^ D / (p : ℝ) ^ β.1.2 := by
    rw [module_map_teichmuller.unitary_approximation_setup.height_data_distance, div_div, ← pow_add]
  have lo : ((d β / p ^ D : ℕ) : ℝ) ≤ d β / (p : ℝ) ^ D := by
    rw [le_div_iff₀ hq]; exact_mod_cast Nat.div_mul_le_self (d β) (p ^ D)
  have up : d β ≤ (d β / p ^ D + 1) * p ^ D := by
    rw [add_mul, one_mul]; exact (Nat.lt_div_mul_add (pow_pos hp D)).le
  have hi : (d β : ℝ) / (p : ℝ) ^ D ≤ (d β / p ^ D : ℕ) + 1 := by
    rw [div_le_iff₀ hq]; exact_mod_cast up
  have one : 1 / (p : ℝ) ^ β.1.2 ≤ 1 := (div_le_one transition_matrix_existence).2 hk
  simp only [normalized_monomial_degree, divide_by_prime_power]
  rw [e]
  refine ⟨div_le_div_of_nonneg_right lo transition_matrix_existence.le, ?_⟩
  calc (d β : ℝ) / (p : ℝ) ^ D / (p : ℝ) ^ β.1.2
        ≤ (((d β / p ^ D : ℕ) : ℝ) + 1) / (p : ℝ) ^ β.1.2 :=
        div_le_div_of_nonneg_right hi transition_matrix_existence.le
    _ = ((d β / p ^ D : ℕ) : ℝ) / (p : ℝ) ^ β.1.2 + 1 / (p : ℝ) ^ β.1.2 := add_div _ _ _
    _ ≤ _ := by linarith

omit [Finite ι] [DecidableEq ι] in
private theorem approximation_error_transfer_power_of_two_bounds {D : ℕ} {d : tree_node_tree_pullback_submodule dep → ℕ} {β : tree_node_tree_pullback_submodule dep} {y r : ℝ}
    (h : |y - module_map_teichmuller.unitary_approximation_setup.height_data_distance p (alg_hom_rename dep) D d β| ≤ r) :
    |y - normalized_monomial_degree p (divide_by_prime_power p D d) β| ≤ r + 1 := by
  obtain ⟨h₁, h₂⟩ := two_function_bound_difference (p := p) D d β
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

omit [Finite ι] [DecidableEq ι] in
private theorem perturbation_bound_power_of_two_bounds {D : ℕ} {d w : tree_node_tree_pullback_submodule dep → ℕ} {β : tree_node_tree_pullback_submodule dep}
    (hw : w β ≤ 2 * p ^ (D + β.1.2)) :
    module_map_teichmuller.unitary_approximation_setup.height_data_distance p (alg_hom_rename dep) D (d + w) β ≤
      module_map_teichmuller.unitary_approximation_setup.height_data_distance p (alg_hom_rename dep) D d β + 2 := by
  have hq : (0 : ℝ) < (p : ℝ) ^ (D + β.1.2) := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have h : (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) ≤ 2 := by
    rw [div_le_iff₀ hq]; exact_mod_cast hw
  have e : module_map_teichmuller.unitary_approximation_setup.height_data_distance p (alg_hom_rename dep) D (d + w) β =
      module_map_teichmuller.unitary_approximation_setup.height_data_distance p (alg_hom_rename dep) D d β + (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
    simp only [module_map_teichmuller.unitary_approximation_setup.height_data_distance, Pi.add_apply, Nat.cast_add, add_div]
  linarith

omit [DecidableEq ι] in
private theorem measurable_set_approximation_ball (P : sieve_parameter_conditions) (a : tree_node_tree_pullback_submodule dep → ℝ) (r : ℝ) :
    MeasurableSet {ω : growth_parameters (tree_node_tree_pullback_submodule dep) | ∀ β, |P.y ω β - a β| ≤ r} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun β => measurableSet_le
    ((((measurable_pi_apply β).comp P.measurable_P_y).sub_const _).abs) measurable_const

variable {N : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)}

omit [Finite ι] in
private theorem lift_monotone_in_predicate {E : Type} [Ring E] [Algebra (alg_closure_zmod_p_unitary_approximation_setup p) E] {C : tree_node_tree_pullback_submodule dep → ℕ}
    {t : grid_index_type C →₀ E} {Q Q' : (tree_node_tree_pullback_submodule dep → ℕ) → Prop} (h : ∀ w, Q w → Q' w) :
    chart_scheme p (alg_closure_zmod_p_unitary_approximation_setup p) t Q ≤ chart_scheme p (alg_closure_zmod_p_unitary_approximation_setup p) t Q' :=
  Submodule.span_mono fun _ ⟨I, hI, e⟩ => ⟨I, h _ hI, e⟩

omit [Finite ι] in
private theorem commutation_from_lift_membership (a : intertwining_operator_data N (alg_hom_rename dep)) {D : ℕ} {s : grid_index_type dep} {f : N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra}
    (h : f ∈ span_of_frobenius_family p (alg_closure_zmod_p_unitary_approximation_setup p) D a.T s) (d : tree_node_tree_pullback_submodule dep → ℕ) :
    f * a.G.π d = a.G.π (d + p ^ D • ⇑s) * f := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    rw [← show level_weight p I = p ^ D • (s : tree_node_tree_pullback_submodule dep → ℕ) from funext hI]
    exact a.commute_pi_shift I d
  | zero => rw [zero_mul, mul_zero]
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | smul c x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]

omit [Finite ι] in
private theorem support_inclusion_lift (a : intertwining_operator_data N (alg_hom_rename dep)) {Q : (tree_node_tree_pullback_submodule dep → ℕ) → Prop}
    {f : N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (h : f ∈ chart_scheme p (alg_closure_zmod_p_unitary_approximation_setup p) a.T Q) (H : Set (tree_node_tree_pullback_submodule dep → ℕ)) :
    (a.G.sub_2 H).map_algEndo f ≤ a.G.sub_2 {d | ∃ d' ∈ H, ∃ w, Q w ∧ d = d' + w} := by
  refine (Submodule.span_le (p := annihilator_submodule_idempotent_annihilator _ _)).2 ?_ h
  rintro _ ⟨I, hI, rfl⟩
  exact monotone_annihilator_subset _ (a.commute_pi_shift I) fun d hd => ⟨d, hd, _, hI, rfl⟩

omit [Finite ι] in
private theorem lift_membership_implies_zero (a : intertwining_operator_data N (alg_hom_rename dep)) {Q : (tree_node_tree_pullback_submodule dep → ℕ) → Prop}
    (hQ : ∀ d w, Q w → a.G.π (d + w) = 0) {f : N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (h : f ∈ chart_scheme p (alg_closure_zmod_p_unitary_approximation_setup p) a.T Q) :
    f = 0 := by
  refine (Submodule.mem_bot (alg_closure_zmod_p_unitary_approximation_setup p)).1 ((Submodule.span_le (p := ⊥)).2 ?_ h)
  rintro _ ⟨I, hI, rfl⟩
  exact (Submodule.mem_bot (alg_closure_zmod_p_unitary_approximation_setup p)).2
    (vanishing_on_all_pi_implies_zero a.G fun d => by rw [a.commute_pi_shift, hQ d _ hI, zero_mul])

variable {Ω : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)} {κ : ℝ} {X : main_structure_unitary_approximation_setup p Ω (alg_hom_rename dep) κ} {P : sieve_parameter_conditions} {D : ℕ} {η : ℝ}

private theorem lift_vanishes_large_index (g : move_compatibility_structure X P D η) (hp : P.R + P.Δ + 2 < p)
    (I : grid_index_type (entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.shifted_j (alg_hom_rename dep))) (β : tree_node_tree_pullback_submodule dep)
    (hI : p ^ (D + β.1.2 + 1) ≤ level_weight p I β) :
    g.a.T I = 0 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine vanishing_on_all_pi_implies_zero g.a.G fun d => ?_
  have zero : g.a.G.π (d + level_weight p I) = 0 := by
    by_contra kernel_nonzero
    have top := g.L.top _ kernel_nonzero β
    have low : (p : ℝ) ^ (D + β.1.2 + 1) ≤ ((d + level_weight p I) β : ℕ) := by
      exact_mod_cast hI.trans (Nat.le_add_left _ _)
    rw [module_map_teichmuller.unitary_approximation_setup.height_data_distance, div_le_iff₀ (pow_pos hp0 _)] at top
    rw [pow_succ'] at low
    have := le_of_mul_le_mul_right (low.trans top) (pow_pos hp0 _)
    linarith
  rw [g.a.commute_pi_shift, zero, zero_mul]

private theorem lift_zero_under_weight_bound (g : move_compatibility_structure X P D η)
    (hp : Fintype.card (tree_node_tree_pullback_submodule dep) * (P.R + P.Δ + 2) < p) {f : g.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra}
    (h : f ∈ chart_scheme p (alg_closure_zmod_p_unitary_approximation_setup p) g.a.T fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)) :
    f = 0 := by
  refine lift_membership_implies_zero g.a (fun d w hw => ?_) h
  by_contra kernel_nonzero
  have up : ∑ β, module_map_teichmuller.unitary_approximation_setup.height_data_distance p (alg_hom_rename dep) D (d + w) β ≤
      Fintype.card (tree_node_tree_pullback_submodule dep) * (P.R + P.Δ + 2) := by
    calc ∑ β, module_map_teichmuller.unitary_approximation_setup.height_data_distance p (alg_hom_rename dep) D (d + w) β ≤ ∑ _β : tree_node_tree_pullback_submodule dep, (P.R + P.Δ + 2) :=
          Finset.sum_le_sum fun β _ => g.L.top _ kernel_nonzero β
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have low : ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) ≤
      ∑ β, module_map_teichmuller.unitary_approximation_setup.height_data_distance p (alg_hom_rename dep) D (d + w) β :=
    Finset.sum_le_sum fun β _ => div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_add_left (w β) (d β)) (by positivity)
  linarith

private def truncated_lift_construction (g : move_compatibility_structure X P D η) :
    constrained_lifting_structure X P η (scaled_finsupp_structure p g.a.G D) (normalized_monomial_degree p) 3 where
  lift := g.L.lift
  mono := g.L.mono
  lift_inf := g.L.lift_inf
  lift_meet_join_eq := g.L.lift_meet_join_eq
  length := g.L.length
  adjusted_value S h := scaled_preserves_power_of_two_bounds_3 (g.L.adjusted_value S h)
  top t ht β := by
    classical
    obtain ⟨d, hd, rfl⟩ :=
      Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 ht))
    have h := g.L.top d (Finsupp.mem_support_iff.1 hd) β
    linarith [(two_function_bound_difference (p := p) D d β).1]
  le_lift t := by
    rw [scaled_preimage]
    refine g.a.G.height_bound_sub fun d hd => (g.L.le_lift d).trans (g.L.mono (X.C.cell_monotone_ae
      (P.measurableSet_P_band_measure_sets_5.inter (measurable_set_approximation_ball P _ _))
      (P.measurableSet_P_band_measure_sets_5.inter (measurable_set_approximation_ball P _ _)) (LE.le.eventuallySubset ?_)))
    rintro ω ⟨hg, hy⟩
    refine ⟨hg, fun β => ?_⟩
    have e : divide_by_prime_power p D d = t := hd
    rw [← e]
    linarith [approximation_error_transfer_power_of_two_bounds (p := p) (hy β)]
  lift_le E hE := by
    rw [scaled_preimage]
    refine (g.L.lift_le E hE).trans (g.a.G.fixed_points_monotone fun d ⟨ω, hω, hy⟩ _ => ⟨ω, hω, fun β => ?_⟩)
    linarith [approximation_error_transfer_power_of_two_bounds (p := p) (hy β)]

private theorem lift_bound_via_finsupp (g : move_compatibility_structure X P D η) (z : tree_node_tree_pullback_submodule dep → ℤ) (T : Finset (tree_node_tree_pullback_submodule dep))
    {J : g.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra}
    (left_kernel_of_one_minus_eps : J ∈ chart_scheme p (alg_closure_zmod_p_unitary_approximation_setup p) g.a.T fun w => ∀ β ∈ T, w β ≤ 2 * p ^ (D + β.1.2))
    (t : tree_node_tree_pullback_submodule dep → ℕ) (c : ℝ) (hc : c ≤ ∑ β ∈ T, (P.A + P.Δ - 6 - normalized_monomial_degree p t β)) :
    ((scaled_finsupp_structure p g.a.G D).sub_2 {t}).map_algEndo (residue_field_eval g.a.T (int_to_witt_vector p (alg_closure_zmod_p_unitary_approximation_setup p) z) * J) ≤
      g.L.lift (X.Y z (finset_sum_zf T) 0 c) := by
  rw [scaled_preimage, Sub.map_algEndo_mul]
  refine ((Sub.gc_map_comap_algEndo _).monotone_l (support_inclusion_lift g.a left_kernel_of_one_minus_eps _)).trans
    (g.a.G.sub_map_sub_le fun d' ⟨d, hd, w, hw, hd'⟩ => ?_)
  subst hd'
  refine g.move z T (d + w) c (hc.trans (Finset.sum_le_sum fun β hβ => ?_))
  have e : divide_by_prime_power p D d = t := hd
  have h₁ := perturbation_bound_power_of_two_bounds (p := p) (d := d) (hw β hβ)
  have h₂ := (two_function_bound_difference (p := p) D d β).2
  rw [← e]
  linarith

private theorem expansion_formula_number_field_approximation_and_witt_vectors {C : Type} (w : C → ℝ) (a : C →₀ ℕ) :
    Finsupp.weight w a = ∑ γ ∈ a.support, (a γ : ℝ) * w γ := by
  simp [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

private theorem single_element_characterization {β : tree_node_tree_pullback_submodule dep} {s : grid_index_type dep}
    (total_coeff_degree : ∀ l, weighted_finsupp_weight_graded_ideal_witt_constructions p (indicator_function_graded_ideal_witt_constructions {l}) s = weighted_finsupp_weight_graded_ideal_witt_constructions p (indicator_function_graded_ideal_witt_constructions {l}) (Finsupp.single β 1))
    (weighted_sum_bound_2 : weighted_sum_sieve_parameters_and_approximation p (Finsupp.single β 1) < weighted_sum_sieve_parameters_and_approximation p s) :
    (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ weighted_finsupp_weight_graded_ideal_witt_constructions p 1 s = 1 / (p : ℝ) ^ β.1.2 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have pos : ∀ k : ℕ, (0 : ℝ) < (p : ℝ) ^ k := fun k => pow_pos (by linarith) k
  have single : ∀ w : tree_node_tree_pullback_submodule dep → ℝ, Finsupp.weight w (Finsupp.single β 1) = w β := fun w => by
    simp [Finsupp.weight_apply]
  have ind : ∀ (l l' : ι), 0 ≤ indicator_function_graded_ideal_witt_constructions {l} l' := fun l l' => by
    simp only [indicator_function_graded_ideal_witt_constructions]; split_ifs <;> norm_num
  have deg : ∀ l, ∑ γ ∈ s.support, (s γ : ℝ) * (indicator_function_graded_ideal_witt_constructions {l} γ.1.1 / (p : ℝ) ^ γ.1.2) =
      indicator_function_graded_ideal_witt_constructions {l} β.1.1 / (p : ℝ) ^ β.1.2 := fun l => by
    have h := total_coeff_degree l
    rwa [weighted_finsupp_weight_graded_ideal_witt_constructions, weighted_finsupp_weight_graded_ideal_witt_constructions, single, expansion_formula_number_field_approximation_and_witt_vectors] at h
  have height : (β.1.2 : ℝ) / (p : ℝ) ^ β.1.2 <
      ∑ γ ∈ s.support, (s γ : ℝ) * (γ.1.2 / (p : ℝ) ^ γ.1.2) := by
    rwa [weighted_sum_sieve_parameters_and_approximation, weighted_sum_sieve_parameters_and_approximation, single, expansion_formula_number_field_approximation_and_witt_vectors] at weighted_sum_bound_2
  have one : ∀ γ ∈ s.support, (1 : ℝ) ≤ s γ := fun γ hγ => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hγ)
  have sub_fin_succ : ∀ γ ∈ s.support, γ.1.1 = β.1.1 := by
    intro γ hγ
    by_contra kernel_nonzero
    have h := deg γ.1.1
    have zero : indicator_function_graded_ideal_witt_constructions {γ.1.1} β.1.1 = 0 := by simp [indicator_function_graded_ideal_witt_constructions, Ne.symm kernel_nonzero]
    have le := Finset.single_le_sum
      (f := fun γ' => (s γ' : ℝ) * (indicator_function_graded_ideal_witt_constructions {γ.1.1} γ'.1.1 / (p : ℝ) ^ γ'.1.2))
      (fun γ' _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (ind _ _) (pos _).le)) hγ
    have hpos : 0 < (s γ : ℝ) * (indicator_function_graded_ideal_witt_constructions {γ.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2) := by
      simp only [indicator_function_graded_ideal_witt_constructions, Finset.mem_singleton, ↓reduceIte]
      exact mul_pos (by linarith [one γ hγ]) (div_pos one_pos (pos _))
    rw [zero, zero_div] at h
    linarith
  refine ⟨fun γ hγ => ⟨sub_fin_succ γ hγ, ?_⟩, ?_⟩
  · by_contra hk
    rw [not_lt] at hk
    set f : tree_node_tree_pullback_submodule dep → ℝ := fun γ' => (s γ' : ℝ) / (p : ℝ) ^ γ'.1.2 with hf
    have nonneg : ∀ γ', 0 ≤ f γ' := fun γ' => div_nonneg (Nat.cast_nonneg _) (pos _).le
    have total : ∑ γ' ∈ s.support, f γ' = 1 / (p : ℝ) ^ β.1.2 := by
      have e : ∀ γ' ∈ s.support,
          (s γ' : ℝ) * (indicator_function_graded_ideal_witt_constructions {β.1.1} γ'.1.1 / (p : ℝ) ^ γ'.1.2) = f γ' := by
        intro γ' h'
        have one' : indicator_function_graded_ideal_witt_constructions {β.1.1} γ'.1.1 = 1 := by simp [indicator_function_graded_ideal_witt_constructions, sub_fin_succ γ' h']
        rw [one']
        simp only [hf]
        ring
      have eβ : indicator_function_graded_ideal_witt_constructions {β.1.1} β.1.1 = 1 := by simp [indicator_function_graded_ideal_witt_constructions]
      rw [← Finset.sum_congr rfl e, deg, eβ]
    have sigma_tendsto_at_top : 1 / (p : ℝ) ^ β.1.2 ≤ f γ :=
      (one_div_le_one_div_of_le (pos _) (pow_le_pow_right₀ hp.le hk)).trans
        (div_le_div_of_nonneg_right (one γ hγ) (pos _).le)
    have split := Finset.add_sum_erase s.support f hγ
    have zero : ∀ γ' ∈ s.support.erase γ, f γ' = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun γ' _ => nonneg γ').1
        (le_antisymm (by linarith) (Finset.sum_nonneg fun γ' _ => nonneg γ'))
    have h_aeval_ne_zero_9 : f γ = 1 / (p : ℝ) ^ β.1.2 := by
      rw [Finset.sum_eq_zero zero, add_zero] at split; linarith
    have hsum : ∑ γ' ∈ s.support, (s γ' : ℝ) * (γ'.1.2 / (p : ℝ) ^ γ'.1.2) = γ.1.2 * f γ := by
      rw [← Finset.add_sum_erase _ _ hγ, Finset.sum_eq_zero fun γ' h' => ?_, add_zero]
      · simp only [hf]; ring
      · calc (s γ' : ℝ) * (γ'.1.2 / (p : ℝ) ^ γ'.1.2) = γ'.1.2 * f γ' := by simp only [hf]; ring
          _ = 0 := by rw [zero γ' h', mul_zero]
    rw [hsum, h_aeval_ne_zero_9, mul_one_div] at height
    have : (γ.1.2 : ℝ) ≤ β.1.2 := by exact_mod_cast hk
    exact absurd height (not_lt.2 (div_le_div_of_nonneg_right this (pos _).le))
  · have := Fintype.ofFinite ι
    rw [weight_equal_if_singleton_weights_equal total_coeff_degree 1, weighted_finsupp_weight_graded_ideal_witt_constructions, single]
    simp

omit [Finite ι] in
private theorem lift_polynomial_decomposition [Fintype ι] {E : Type} [Ring E] [Algebra (alg_closure_zmod_p_unitary_approximation_setup p) E]
    {T : grid_index_type (entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.shifted_j dep) →₀ E} {e : (ι → ℤ) → computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep}
    {ϱ : computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep →ₐ[alg_closure_zmod_p_unitary_approximation_setup p] E} {ν : tree_node_tree_pullback_submodule dep → E} (hl : Lift p (alg_closure_zmod_p_unitary_approximation_setup p) D T e ϱ ν) (β : tree_node_tree_pullback_submodule dep) :
    ∃ r : grid_index_type dep →₀ E, ϱ (MvPolynomial.X β) = ν β + (r.sum fun _ f => f) ∧
      ∀ s, r s ∈ span_of_frobenius_family p (alg_closure_zmod_p_unitary_approximation_setup p) D T s ∧ (s ∈ r.support →
        (∀ l, weighted_finsupp_weight_graded_ideal_witt_constructions p (indicator_function_graded_ideal_witt_constructions {l}) s = weighted_finsupp_weight_graded_ideal_witt_constructions p (indicator_function_graded_ideal_witt_constructions {l}) (Finsupp.single β 1)) ∧
          weighted_sum_sieve_parameters_and_approximation p (Finsupp.single β 1) < weighted_sum_sieve_parameters_and_approximation p s) := by
  classical
  have h := hl.lead (Finsupp.single β 1) Finset.univ.toList (Finset.nodup_toList _)
    fun β' => Finset.mem_toList.2 (Finset.mem_univ β')
  have prod :
      (Finset.univ.toList.map fun β' => ν β' ^ (Finsupp.single β 1 : grid_index_type dep) β').prod = ν β := by
    rw [List.prod_map_eq_pow_single β _ fun β' kernel_nonzero _ => by simp [Ne.symm kernel_nonzero],
      List.count_eq_one_of_mem (Finset.nodup_toList _) (Finset.mem_toList.2 (Finset.mem_univ β)),
      pow_one, Finsupp.single_eq_same, pow_one]
  rw [prod, ← MvPolynomial.X] at h
  obtain ⟨r, hr, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 h
  refine ⟨r, by rw [hsum]; abel, fun s => ⟨SetLike.le_def.1 (iSup_le fun _ => le_rfl) (hr s),
    fun hs => ?_⟩⟩
  by_contra kernel_nonzero
  exact Finsupp.mem_support_iff.1 hs
    ((Submodule.mem_bot (alg_closure_zmod_p_unitary_approximation_setup p)).1 (SetLike.le_def.1 (iSup_le fun h => (kernel_nonzero h).elim) (hr s)))

omit [Finite ι] in
private theorem finset_indicator_single (β : tree_node_tree_pullback_submodule dep) : finset_sum_zf {β} = Pi.single β 1 :=
  funext fun γ => by by_cases h : γ = β <;> simp [finset_sum_zf, h]

end Action

theorem spectral_gap_conjecture_restated : spectral_gap_conjecture := by
  intro p _ ι _ _ dep
  obtain ⟨π, e, hd, hl⟩ := entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.taylor_partial_sum p dep (alg_closure_zmod_p_unitary_approximation_setup p)
  refine ⟨π, e, hd, fun Ω κ X P D η hR hp g => ?_⟩
  have cut : ∀ β : tree_node_tree_pullback_submodule dep, P.R + P.Δ + 2 < p := fun β => by
    have : (1 : ℝ) ≤ Fintype.card (tree_node_tree_pullback_submodule dep) := by exact_mod_cast Fintype.card_pos_iff.2 ⟨β⟩
    nlinarith
  obtain ⟨ϱ, ν, hlift⟩ := hl g.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra D g.a.T g.a.rep fun I β hI =>
    lift_vanishes_large_index g (cut β) I β hI
  choose r hr using lift_polynomial_decomposition hlift
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨{ N := g.N, G := scaled_finsupp_structure p g.a.G D, ϱ := ϱ, ν := ν, r := r
            generator := fun β => (hr β).1
            sieve_swap_invariance := fun β t => by
              rw [← Finsupp.single_eq_pi_single]
              exact commutation_under_truncation hp0 (commutation_from_lift_membership g.a (hlift.in_ball β)) t
            commute_pi_mul := fun β s t => commutation_under_truncation hp0 (commutation_from_lift_membership g.a ((hr β).2 s).1) t
            support_coefficient := fun β s hs => single_element_characterization (((hr β).2 s).2 hs).1 (((hr β).2 s).2 hs).2
            commute := fun β β' s s' =>
              ⟨commute_elements_in_specialization g.a.rep (hlift.in_ball β) (hlift.in_ball β'),
                commute_elements_in_specialization g.a.rep (hlift.in_ball β) ((hr β').2 s').1,
                commute_elements_in_specialization g.a.rep ((hr β).2 s).1 ((hr β').2 s').1⟩
            L := truncated_lift_construction g
            point := fun z T t c hc => ?_
            last := fun β => ?_ }⟩
  · obtain ⟨J, left_kernel_of_one_minus_eps, h_sum_bound_4⟩ := hlift.point z
    rw [sub_eq_zero.1 (lift_zero_under_weight_bound g hp h_sum_bound_4)]
    exact lift_bound_via_finsupp g _ T (lift_monotone_in_predicate (fun w hw β _ => hw β) left_kernel_of_one_minus_eps) t c hc
  · obtain ⟨J, left_kernel_of_one_minus_eps, f, rational_in_zmultiples_implies_zero, hf⟩ := hlift.top β
    refine ⟨f, rational_in_zmultiples_implies_zero, fun t c hc => ?_⟩
    rw [← hf, ← finset_indicator_single β]
    refine lift_bound_via_finsupp g _ {β} (lift_monotone_in_predicate (fun w hw β' hβ' => ?_) left_kernel_of_one_minus_eps) t c ?_
    · rw [Finset.mem_singleton.1 hβ']; exact hw.1
    · rw [Finset.sum_singleton]; exact hc

end bounded_height_framework.power_of_two_bounds_2
