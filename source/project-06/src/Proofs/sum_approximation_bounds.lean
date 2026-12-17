import Proofs.property_transference_main
import Proofs.ultrafilter_prime_limit
import Proofs.measure_total_variation

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.B
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions bounded_height_framework.G
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula search_witness ultrafilter_data)

theorem sum_difference_bound {α : Type} (l : List α) (F G : α → ℝ) (e : ℝ) (h : ∀ x ∈ l, |F x - G x| ≤ e) :
    |(l.map F).sum - (l.map G).sum| ≤ l.length * e := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have e1 : (List.map F (a :: l)).sum - (List.map G (a :: l)).sum =
        (F a - G a) + ((l.map F).sum - (l.map G).sum) := by
      simp only [List.map_cons, List.sum_cons]; ring
    rw [e1, List.length_cons]
    push_cast
    calc _ ≤ |F a - G a| + |(l.map F).sum - (l.map G).sum| := abs_add_le _ _
      _ ≤ e + l.length * e := add_le_add h1 h2
      _ = (l.length + 1) * e := by ring

theorem sum_abs_bound_sum_approximation_bounds {α : Type} (l : List α) (F : α → ℝ) (e : ℝ) (h : ∀ x ∈ l, |F x| ≤ e) :
    |(l.map F).sum| ≤ l.length * e := by
  have := sum_difference_bound l F (fun _ => 0) e fun x hx => by rw [sub_zero]; exact h x hx
  have e0 : (l.map fun _ => (0 : ℝ)).sum = 0 := by simp
  rwa [e0, sub_zero] at this

theorem sum_div_distrib {α : Type} (l : List α) (F : α → ℝ) (c : ℝ) :
    (l.map fun f => F f / c).sum = (l.map F).sum / c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_div]

theorem abs_product_bound_sum_approximation_bounds {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem abs_triple_product_bound {x y z X Y Z : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z) : |x * y * z| ≤ X * Y * Z :=
  abs_product_bound_sum_approximation_bounds (abs_product_bound_sum_approximation_bounds hx hy) hz

theorem approximate_division_bound {L D ℓ δ : ℝ} (hℓ : 0 < ℓ) (h : |L - ℓ * D| ≤ δ * ℓ) : |D - L / ℓ| ≤ δ := by
  have e : D - L / ℓ = (ℓ * D - L) / ℓ := by rw [sub_div, mul_div_cancel_left₀ _ hℓ.ne']
  rw [e, abs_div, abs_of_pos hℓ, div_le_iff₀ hℓ, abs_sub_comm]
  exact h

theorem scaled_sum_inequality {α : Type} (l : List α) (c direct_sum_preserves_structure LT : α → ℝ) (A frobenius_lift_framework ℓ : ℝ) (hℓ : 0 < ℓ)
    (h : A * frobenius_lift_framework ≤ (l.map fun f => c f * (direct_sum_preserves_structure f + LT f)).sum) :
    A * (frobenius_lift_framework / ℓ) ≤ (l.map fun f => c f * (direct_sum_preserves_structure f / ℓ + LT f / ℓ)).sum := by
  have e : (l.map fun f => c f * (direct_sum_preserves_structure f / ℓ + LT f / ℓ)) = l.map fun f => c f * (direct_sum_preserves_structure f + LT f) / ℓ :=
    List.map_congr_left fun f _ => by ring
  rw [e, sum_div_distrib, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h hℓ.le

theorem nat_sum_geq_element {α : Type} (l : List α) (F : α → ℕ) (a : α) (h : a ∈ l) : F a ≤ (l.map F).sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem perturbed_sum_inequality {α : Type} (l : List α) (a a' g fin_prefix real_part mv_poly_with_list_vars_type filtration_dual : α → ℝ) (γ img_of_X separating_polynomial k ε η : ℝ)
    (hg : ∀ f ∈ l, 0 ≤ g f ∧ g f ≤ k) (ha : ∀ f ∈ l, 0 ≤ a f ∧ a f ≤ 2) (ha' : ∀ f ∈ l, |a' f - a f| ≤ ε)
    (hP : ∀ f ∈ l, |mv_poly_with_list_vars_type f - fin_prefix f| ≤ η) (hT : ∀ f ∈ l, |filtration_dual f - real_part f| ≤ η)
    (hP1 : ∀ f ∈ l, |mv_poly_with_list_vars_type f| ≤ 1) (analytic_approx : ∀ f ∈ l, |filtration_dual f| ≤ 1) (hK1 : |separating_polynomial| ≤ 1) (hK : |separating_polynomial - img_of_X| ≤ η)
    (hγ : 0 ≤ γ ∧ γ ≤ k) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (h : ((l.map fun f => a f * g f).sum - γ) * img_of_X ≤ (l.map fun f => a f * g f * (fin_prefix f + real_part f)).sum) :
    ((l.map fun f => a' f * g f).sum - γ) * separating_polynomial ≤ (l.map fun f => a' f * g f * (mv_poly_with_list_vars_type f + filtration_dual f)).sum +
      ((l.length : ℝ) * (ε * k) + ((l.length : ℝ) * (2 * k) + k) * η +
        (l.length : ℝ) * (ε * k * 2 + 2 * k * (η + η))) := by
  have hk : 0 ≤ k := hγ.1.trans hγ.2
  have e1 : |(l.map fun f => a' f * g f).sum - (l.map fun f => a f * g f).sum| ≤ l.length * (ε * k) :=
    sum_difference_bound l _ _ _ fun f hf => by
      rw [← sub_mul, abs_mul, abs_of_nonneg (hg f hf).1]
      exact mul_le_mul (ha' f hf) (hg f hf).2 (hg f hf).1 hε
  have e2 : |(l.map fun f => a f * g f).sum| ≤ l.length * (2 * k) :=
    sum_abs_bound_sum_approximation_bounds l _ _ fun f hf => by
      rw [abs_of_nonneg (mul_nonneg (ha f hf).1 (hg f hf).1)]
      exact mul_le_mul (ha f hf).2 (hg f hf).2 (hg f hf).1 (by norm_num)
  have bounded_rational_projection_from_linear_map := sum_difference_bound l (fun f => a' f * g f * (mv_poly_with_list_vars_type f + filtration_dual f)) (fun f => a f * g f * (fin_prefix f + real_part f))
    (ε * k * 2 + 2 * k * (η + η)) fun f hf => by
      have partial_diag_product : a' f * g f * (mv_poly_with_list_vars_type f + filtration_dual f) - a f * g f * (fin_prefix f + real_part f) =
          (a' f - a f) * g f * (mv_poly_with_list_vars_type f + filtration_dual f) + a f * g f * ((mv_poly_with_list_vars_type f - fin_prefix f) + (filtration_dual f - real_part f)) := by ring
      have hg' : |g f| ≤ k := by rw [abs_of_nonneg (hg f hf).1]; exact (hg f hf).2
      have main_implication_one_holds_number_theoretic_transfer : |a f| ≤ 2 := by rw [abs_of_nonneg (ha f hf).1]; exact (ha f hf).2
      have hs : |mv_poly_with_list_vars_type f + filtration_dual f| ≤ 2 := (abs_add_le _ _).trans (by linarith [hP1 f hf, analytic_approx f hf])
      have hd : |(mv_poly_with_list_vars_type f - fin_prefix f) + (filtration_dual f - real_part f)| ≤ η + η := (abs_add_le _ _).trans (add_le_add (hP f hf) (hT f hf))
      rw [partial_diag_product]
      exact (abs_add_le _ _).trans (add_le_add (abs_triple_product_bound (ha' f hf) hg' hs) (abs_triple_product_bound main_implication_one_holds_number_theoretic_transfer hg' hd))
  have inclusion_inl_inl_cast : |((l.map fun f => a' f * g f).sum - (l.map fun f => a f * g f).sum) * separating_polynomial| ≤ l.length * (ε * k) * 1 :=
    abs_product_bound_sum_approximation_bounds e1 hK1
  have h_sum_approx : |(l.map fun f => a f * g f).sum - γ| ≤ l.length * (2 * k) + k := by
    rw [abs_le] at e2 ⊢; constructor <;> linarith [hγ.1, hγ.2]
  have inclusion_inl_inr_cast := abs_product_bound_sum_approximation_bounds h_sum_approx hK
  have poly_sum_diff_eq : ((l.map fun f => a' f * g f).sum - γ) * separating_polynomial - ((l.map fun f => a f * g f).sum - γ) * img_of_X =
      ((l.map fun f => a' f * g f).sum - (l.map fun f => a f * g f).sum) * separating_polynomial +
        ((l.map fun f => a f * g f).sum - γ) * (separating_polynomial - img_of_X) := by ring
  rw [abs_le] at inclusion_inl_inl_cast inclusion_inl_inr_cast bounded_rational_projection_from_linear_map
  nlinarith [inclusion_inl_inl_cast.1, inclusion_inl_inl_cast.2, inclusion_inl_inr_cast.1, inclusion_inl_inr_cast.2, bounded_rational_projection_from_linear_map.1, bounded_rational_projection_from_linear_map.2]

def make_hyperfilter_from_tendsto (J : ℕ → ℝ) (left_kernel_of_one_minus_eps : Tendsto J atTop atTop) (n : ℕ) : ultrafilter_growth_data :=
  ⟨hyperfilter ℕ, by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite, J, left_kernel_of_one_minus_eps, n⟩

def swap_args_to_indexed_family {V ι : Type} (y : ℕ → V → ι → ℤ) : V → ι → integer_sequences := fun v l i => y i v l

theorem ratio_tendsto_liminf_bound {R : ultrafilter_growth_data} {z : ℕ → ℝ} {b c : ℝ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), b * R.J i ≤ z i ∧ z i ≤ c * R.J i) (hb : 0 ≤ b) :
    Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.weight_function_sieve_bilinear_intersection_axioms z)) ∧ b ≤ R.weight_function_sieve_bilinear_intersection_axioms z ∧ R.weight_function_sieve_bilinear_intersection_axioms z ≤ c := by
  have hb' : ∀ᶠ i in (R.U : Filter ℕ), b ≤ z i / R.J i ∧ z i / R.J i ≤ c := by
    filter_upwards [h, (ultrafilter_growth_data.ultrafilter_J_tendsto_atTop (R := R)).eventually_gt_atTop 0] with i hi left_kernel_of_one_minus_eps
    exact ⟨(le_div_iff₀ left_kernel_of_one_minus_eps).2 hi.1, (div_le_iff₀ left_kernel_of_one_minus_eps).2 hi.2⟩
  have ht : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.weight_function_sieve_bilinear_intersection_axioms z)) :=
    ultrafilter_growth_data.bounded_implies_ultrafilter_converges (C := c) (hb'.mono fun i hi => (abs_of_nonneg (hb.trans hi.1)).trans_le hi.2)
  exact ⟨ht, ge_of_tendsto ht (hb'.mono fun _ hi => hi.1), le_of_tendsto ht (hb'.mono fun _ hi => hi.2)⟩

theorem ratio_liminf_zero_when_sublinear {R : ultrafilter_growth_data} {z : ℕ → ℝ} (h0 : ∀ i, 0 ≤ z i) (h : ∀ i : ℕ, (i : ℝ) * z i ≤ R.J i)
    (left_kernel_of_one_minus_eps : ∀ i : ℕ, (i : ℝ) ≤ R.J i) : R.weight_function_sieve_bilinear_intersection_axioms z = 0 := by
  unfold ultrafilter_growth_data.weight_function_sieve_bilinear_intersection_axioms
  refine ultrafilter_growth_data.limit_of_eventually_constant ?_
  have extension_defect : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ i := (eventually_ge_atTop 1).filter_mono R.hU
  refine squeeze_zero' ?_ ?_ (tendsto_one_div_atTop_nhds_zero_nat.mono_left R.hU)
  · filter_upwards [extension_defect] with i hi
    exact div_nonneg (h0 i) ((Nat.cast_nonneg i).trans (left_kernel_of_one_minus_eps i))
  · filter_upwards [extension_defect] with i hi
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hJ' : 0 < R.J i := lt_of_lt_of_le (by linarith) (left_kernel_of_one_minus_eps i)
    rw [div_le_div_iff₀ hJ' (by linarith)]
    linarith [h i]

theorem abs_int_le_exp_log (x : ℤ) : |(x : ℝ)| ≤ Real.exp (negation_vector x) := by
  rw [negation_vector, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]; exact le_max_right _ _

theorem log_bounded_implies_summability {R : ultrafilter_growth_data} (u : integer_sequences) (C : ℝ) (h : ∀ i, negation_vector (u i) ≤ C * R.J i) : R.subexponential_growth_ultrafilter_limit_independence u :=
  ⟨C, Eventually.of_forall fun i => by
    have := (abs_int_le_exp_log (u i)).trans (Real.exp_le_exp.2 (h i))
    simpa [Int.cast_abs] using this⟩

theorem log_of_positive_integer_identity {x : ℤ} (hx : 0 < x) : Real.log ((x.toNat : ℕ) : ℝ) = negation_vector x := by
  have h1 : ((x.toNat : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx.le
  have h_coeff_eq_8 : (1 : ℤ) ≤ x := by omega
  have h2 : (1 : ℝ) ≤ x := by exact_mod_cast h_coeff_eq_8
  rw [h1, negation_vector, abs_of_pos (by linarith), max_eq_right h2]

theorem cross_term_bounded_by_one {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (x x' : boolean_formula (move_type ι V)) : |height_data_distance p dep N y x x'| ≤ 1 := by
  unfold height_data_distance
  generalize x.eval (zmod_to_submodule p dep N y) = A
  generalize x'.eval (zmod_to_submodule p dep N y) = B
  have h1 : Module.finrank (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) B ≤ Module.finrank (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ↥(A ⊔ B) :=
    Submodule.finrank_mono le_sup_right
  have h2 := Submodule.finrank_le (A ⊔ B)
  have h_coeff_eq_8 := (Nat.cast_le (α := ℝ)).2 h1
  have h2' := (Nat.cast_le (α := ℝ)).2 h2
  have h0 := Nat.cast_nonneg (α := ℝ) (Module.finrank (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) B)
  rw [abs_le, module_map_teichmuller.relative_rank_complement]
  constructor
  · exact le_trans (by norm_num) (div_nonneg (by linarith) (Nat.cast_nonneg _))
  · exact div_le_one_of_le₀ (by linarith) (Nat.cast_nonneg _)

theorem filter_eventually_forall_list {α β : Type} {F : Filter β} (l : List α) {P : α → β → Prop}
    (h : ∀ a ∈ l, ∀ᶠ x in F, P a x) : ∀ᶠ x in F, ∀ a ∈ l, P a x := by
  induction l with
  | nil => exact Eventually.of_forall fun _ a ha => by simp at ha
  | cons b l ih =>
    filter_upwards [h b List.mem_cons_self, ih fun a ha => h a (List.mem_cons_of_mem _ ha)] with x hb hl
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    exacts [hb, hl a ha]

theorem pairwise_uniform_in_param {α β : Type} {l : List α} {P : β → α → α → Prop} (h : ∀ b, l.Pairwise (P b)) :
    l.Pairwise (fun x x' => ∀ b, P b x x') := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    exact List.pairwise_cons.2 ⟨fun x hx b => (List.pairwise_cons.1 (h b)).1 x hx,
      ih fun b => (List.pairwise_cons.1 (h b)).2⟩

def rule_pair_list (T : problem_data) : List (boolean_formula (move_type T.ι T.V) × boolean_formula (move_type T.ι T.V)) :=
  T.rules.flatMap fun r => (r.S, r.K T.o) :: r.pl.flatMap fun f => [(r.S, f.P), (r.S, .atom (.t r.z {f.ϖ} r.θ))]

theorem rule_primary_pair_in_list {T : problem_data} {r : rule_2 T.ι T.V} (hr : r ∈ T.rules) : (r.S, r.K T.o) ∈ rule_pair_list T :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_cons_self⟩
theorem rule_premise_pair_in_list {T : problem_data} {r : rule_2 T.ι T.V} (hr : r ∈ T.rules) {f : rule_entry T.ι T.V} (hf : f ∈ r.pl) :
    (r.S, f.P) ∈ rule_pair_list T :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, List.mem_cons_self⟩)⟩
theorem rule_atom_pair_in_list {T : problem_data} {r : rule_2 T.ι T.V} (hr : r ∈ T.rules) {f : rule_entry T.ι T.V} (hf : f ∈ r.pl) :
    (r.S, boolean_formula.atom (move_type.t r.z {f.ϖ} r.θ)) ∈ rule_pair_list T :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf,
    List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)⟩

theorem rule_degree_bounds {T : problem_data} (hT : T.problem_valid) {r : rule_2 T.ι T.V} (hr : r ∈ T.rules) :
    (0 ≤ r.γ ∧ r.γ ≤ T.k) ∧ ∀ f ∈ r.pl, f.P.holds_free_lattice_evaluation (move_type.valid_encoding_structure_conditional_midpoint_protocol T.k) ∧ 0 ≤ f.g + r.θ ∧ f.g + r.θ ≤ T.k := by
  obtain ⟨-, hK, -⟩ := hT.rule r hr
  obtain ⟨h0, hl⟩ := (boolean_formula.list_operation_preserves_predicate _ _ _).1 hK
  refine ⟨⟨h0.1.2.2.1, h0.1.2.2.2⟩, fun f hf => ?_⟩
  have h := hl _ (List.mem_map.2 ⟨f, hf, rfl⟩)
  exact ⟨h.1.mono fun a ha => ha.1, h.2.1.2.1, h.2.1.2.2⟩

theorem all_pairs_degree_bounded {T : problem_data} (hT : T.problem_valid) :
    ∀ q ∈ rule_pair_list T, q.1.holds_free_lattice_evaluation (move_type.valid_encoding_structure_conditional_midpoint_protocol T.k) ∧ q.2.holds_free_lattice_evaluation (move_type.valid_encoding_structure_conditional_midpoint_protocol T.k) := by
  intro q hq
  obtain ⟨r, hr, hq⟩ := List.mem_flatMap.1 hq
  obtain ⟨hS, hK, -⟩ := hT.rule r hr
  rcases List.mem_cons.1 hq with rfl | hq
  · exact ⟨hS, hK.mono fun a ha => ha.1⟩
  · obtain ⟨f, hf, hq⟩ := List.mem_flatMap.1 hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨hS, ((rule_degree_bounds hT hr).2 f hf).1⟩
    · rw [List.mem_singleton] at hq
      subst hq
      exact ⟨hS, ⟨Finset.singleton_nonempty _, hS.2⟩⟩

section family_of_points
variable {T : problem_data} (hT : T.problem_valid) {J : ℕ → ℝ} (left_kernel_of_one_minus_eps : Tendsto J atTop atTop) {y : ℕ → T.V → T.ι → ℤ}
  (hV : ∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i))
include hT hV

theorem bounded_integer_function_le_two (i : ℕ) (v : T.V) (l : T.ι) : negation_vector (y i v l) ≤ 2 * J i := by
  have transition_matrix_existence : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have j_squared_eq_neg_one : 0 ≤ J i := (Nat.cast_nonneg i).trans (hV i).1
  have ht := (hT.tau l).2
  have from_membership : (0 : ℝ) < 1 / T.k := one_div_pos.2 transition_matrix_existence
  exact ((hV i).2.adm v l).trans (mul_le_mul_of_nonneg_right (by linarith) j_squared_eq_neg_one)

theorem eval_y_v_is_nonzero (v : T.V) : valid_params_structure (make_hyperfilter_from_tendsto J left_kernel_of_one_minus_eps T.n) T.τ (swap_args_to_indexed_family y v) := by
  intro l
  have transition_matrix_existence : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have from_membership : (0 : ℝ) < 1 / T.k := one_div_pos.2 transition_matrix_existence
  refine ⟨log_bounded_implies_summability _ 2 fun i => bounded_integer_function_le_two hT hV i v l, ?_⟩
  have := (ratio_tendsto_liminf_bound (R := make_hyperfilter_from_tendsto J left_kernel_of_one_minus_eps T.n) (z := fun i => negation_vector (y i v l)) (b := 0) (c := T.τ l - 1 / T.k)
    (Eventually.of_forall fun i => ⟨by rw [zero_mul]; exact Real.log_nonneg (le_max_left _ _),
      (hV i).2.adm v l⟩) le_rfl).2.2
  exact lt_of_le_of_lt this (by linarith)

theorem eval_y_small_vertices_positive (v : T.V) (boolean_component_weight : v ∈ T.small) : G.vanishing_condition_transference_main (make_hyperfilter_from_tendsto J left_kernel_of_one_minus_eps T.n) (swap_args_to_indexed_family y v) := fun l =>
  ⟨log_bounded_implies_summability _ 2 fun i => bounded_integer_function_le_two hT hV i v l,
    ratio_liminf_zero_when_sublinear (fun i => Real.log_nonneg (le_max_left _ _)) (fun i => (hV i).2.small v boolean_component_weight l) fun i => (hV i).1⟩

theorem eval_y_origin_is_zero : swap_args_to_indexed_family y T.o = 0 := by
  funext l i
  show y i T.o l = 0
  rw [(hV i).2.zero]
  rfl

theorem rule_weight_dichotomy {r : rule_2 T.ι T.V} (hr : r ∈ T.rules) (l : T.ι) :
    r.ω l = T.τ l ∨ r.ω l = 0 ∧ swap_args_to_indexed_family y r.z l = 0 := by
  by_cases h : r.ω l = T.τ l
  · exact Or.inl h
  · exact Or.inr ⟨(((hV 0).2.wt r hr l).resolve_left h).1,
      funext fun i => (((hV i).2.wt r hr l).resolve_left h).2⟩

theorem rule_pl_coefficient_positive {r : rule_2 T.ι T.V} (hr : r ∈ T.rules) {f : rule_entry T.ι T.V} (hf : f ∈ r.pl) (i : ℕ) :
    0 < y i r.z f.ϖ :=
  (((hV i).2.index_to_variable r hr).1 f hf).1

theorem rule_pl_depth_bounds {r : rule_2 T.ι T.V} (hr : r ∈ T.rules) {f : rule_entry T.ι T.V} (hf : f ∈ r.pl) :
    Tendsto (fun i => negation_vector (y i r.z f.ϖ) / J i) ((make_hyperfilter_from_tendsto J left_kernel_of_one_minus_eps T.n).U : Filter ℕ)
        (𝓝 ((place_type_measure_minkowski_constructions.fin (G_toNat_extraction (swap_args_to_indexed_family y) r.z f.ϖ)).depth (make_hyperfilter_from_tendsto J left_kernel_of_one_minus_eps T.n))) ∧
      1 / (T.k : ℝ) ≤ (place_type_measure_minkowski_constructions.fin (G_toNat_extraction (swap_args_to_indexed_family y) r.z f.ϖ)).depth (make_hyperfilter_from_tendsto J left_kernel_of_one_minus_eps T.n) ∧
      (place_type_measure_minkowski_constructions.fin (G_toNat_extraction (swap_args_to_indexed_family y) r.z f.ϖ)).depth (make_hyperfilter_from_tendsto J left_kernel_of_one_minus_eps T.n) ≤ (T.τ f.ϖ - 1 / T.k) / 2 := by
  have transition_matrix_existence : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have e : (place_type_measure_minkowski_constructions.fin (G_toNat_extraction (swap_args_to_indexed_family y) r.z f.ϖ)).depth (make_hyperfilter_from_tendsto J left_kernel_of_one_minus_eps T.n) = (make_hyperfilter_from_tendsto J left_kernel_of_one_minus_eps T.n).weight_function_sieve_bilinear_intersection_axioms fun i => negation_vector (y i r.z f.ϖ) := by
    unfold place_type_measure_minkowski_constructions.depth
    congr 1
    funext i
    exact log_of_positive_integer_identity (rule_pl_coefficient_positive hT hV hr hf i)
  have hb : ∀ i, 1 / (T.k : ℝ) * (make_hyperfilter_from_tendsto J left_kernel_of_one_minus_eps T.n).J i ≤ negation_vector (y i r.z f.ϖ) ∧
      negation_vector (y i r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) / 2 * (make_hyperfilter_from_tendsto J left_kernel_of_one_minus_eps T.n).J i := by
    intro i
    obtain ⟨-, h1, h2⟩ := ((hV i).2.index_to_variable r hr).1 f hf
    show 1 / (T.k : ℝ) * J i ≤ _ ∧ _ ≤ (T.τ f.ϖ - 1 / T.k) / 2 * J i
    constructor
    · rw [one_div_mul_eq_div]; exact h1
    · linarith
  rw [e]
  exact ratio_tendsto_liminf_bound (Eventually.of_forall hb) (one_div_pos.2 transition_matrix_existence).le

theorem rule_pl_fin_property {r : rule_2 T.ι T.V} (hr : r ∈ T.rules) {f : rule_entry T.ι T.V} (hf : f ∈ r.pl) :
    (place_type_measure_minkowski_constructions.fin (G_toNat_extraction (swap_args_to_indexed_family y) r.z f.ϖ)).valid_encoding_structure_conditional_midpoint_protocol (make_hyperfilter_from_tendsto J left_kernel_of_one_minus_eps T.n) := by
  have transition_matrix_existence : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  refine ⟨?_, ?_, fun _ h => by cases h⟩
  · filter_upwards [(eventually_ge_atTop 1).filter_mono (make_hyperfilter_from_tendsto J left_kernel_of_one_minus_eps T.n).hU] with i hi
    show 2 ≤ (y i r.z f.ϖ).toNat
    have hp := rule_pl_coefficient_positive hT hV hr hf i
    obtain ⟨-, h1, -⟩ := ((hV i).2.index_to_variable r hr).1 f hf
    by_contra hlt
    have h_coeff_eq_8 : y i r.z f.ϖ = 1 := by omega
    rw [h_coeff_eq_8] at h1
    have e1 : negation_vector 1 = 0 := by simp [negation_vector]
    rw [e1] at h1
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have : 0 < J i / T.k := div_pos (by linarith [(hV i).1]) transition_matrix_existence
    linarith
  · refine log_bounded_implies_summability _ 2 fun i => ?_
    show negation_vector (((y i r.z f.ϖ).toNat : ℕ) : ℤ) ≤ 2 * J i
    rw [Int.toNat_of_nonneg (rule_pl_coefficient_positive hT hV hr hf i).le]
    exact bounded_integer_function_le_two hT hV i _ _

theorem rule_pl_pairwise_separation {r : rule_2 T.ι T.V} (hr : r ∈ T.rules) :
    r.pl.Pairwise (fun f f' => (place_type_measure_minkowski_constructions.fin (G_toNat_extraction (swap_args_to_indexed_family y) r.z f.ϖ)).places_are_coprime (make_hyperfilter_from_tendsto J left_kernel_of_one_minus_eps T.n) (.fin (G_toNat_extraction (swap_args_to_indexed_family y) r.z f'.ϖ))) := by
  have h_submodule_pow_le := pairwise_uniform_in_param (fun i => ((hV i).2.index_to_variable r hr).2)
  refine h_submodule_pow_le.imp_of_mem @fun f f' hf hf' h => ?_
  show ∀ᶠ i in ((make_hyperfilter_from_tendsto J left_kernel_of_one_minus_eps T.n).U : Filter ℕ), Nat.Coprime (G_toNat_extraction (swap_args_to_indexed_family y) r.z f.ϖ i) (G_toNat_extraction (swap_args_to_indexed_family y) r.z f'.ϖ i)
  refine Eventually.of_forall fun i => ?_
  show Nat.Coprime (y i r.z f.ϖ).toNat (y i r.z f'.ϖ).toNat
  rw [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg (rule_pl_coefficient_positive hT hV hr hf i).le,
    Int.toNat_of_nonneg (rule_pl_coefficient_positive hT hV hr hf' i).le]
  exact h i

end family_of_points

theorem rule_sum_approximation_bound {T : problem_data} (hT : T.problem_valid) {r : rule_2 T.ι T.V} (hr : r ∈ T.rules) {𝔏 : Type} [valued_complete_lattice 𝔏]
    (ev : boolean_formula (move_type T.ι T.V) → 𝔏) (D : boolean_formula (move_type T.ι T.V) → boolean_formula (move_type T.ι T.V) → ℝ)
    (hD : ∀ x x', |D x x'| ≤ 1) (a a' : rule_entry T.ι T.V → ℝ) {ℓ δ : ℝ} {m : ℕ} (hℓ : 0 < ℓ)
    (hp : ∀ q ∈ rule_pair_list T, |valued_lattice.rel (ev q.1) (ev q.2) - ℓ * D q.1 q.2| ≤ δ * ℓ)
    (h_sum_filter : ((r.pl.map fun f => a f * f.g).sum - r.γ) * valued_lattice.rel (ev r.S) (ev (r.K T.o)) ≤
      (r.pl.map fun f => a f * f.g *
        (valued_lattice.rel (ev r.S) (ev f.P) + valued_lattice.rel (ev r.S) (ev (.atom (.t r.z {f.ϖ} r.θ))))).sum)
    (hd : ∀ f ∈ r.pl, |a' f - a f| ≤ δ)
    (ha : ∀ f ∈ r.pl, 1 / (T.k : ℝ) ≤ a f ∧ a f ≤ (T.τ f.ϖ - 1 / T.k) / 2)
    (h_det_eq_9 : δ = 1 / (10 * T.k * T.k * (m + 1))) (hm : m = (T.rules.map fun r => r.pl.length).sum) :
    ((r.pl.map fun f => a' f * f.g).sum - r.γ) * D r.S (r.K T.o) ≤
      (r.pl.map fun f => a' f * f.g * (D r.S f.P + D r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / T.k := by
  have transition_matrix_existence : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have from_membership : (0 : ℝ) < 1 / T.k := one_div_pos.2 transition_matrix_existence
  have hδ : 0 < δ := by rw [h_det_eq_9]; positivity
  have hlen : (r.pl.length : ℝ) ≤ m := by rw [hm]; exact_mod_cast nat_sum_geq_element T.rules (fun r => r.pl.length) r hr
  have h_eta := rule_degree_bounds hT hr
  have hθ := (hT.rule r hr).1.2
  have ap : ∀ q ∈ rule_pair_list T, |D q.1 q.2 - valued_lattice.rel (ev q.1) (ev q.2) / ℓ| ≤ δ := fun q hq => approximate_division_bound hℓ (hp q hq)
  have hτ2 : ∀ l, (T.τ l : ℝ) < 2 := fun l => lt_of_le_of_lt (hT.tau l).2 (by linarith)
  have key := perturbed_sum_inequality r.pl a a' (fun f => f.g) (fun f => valued_lattice.rel (ev r.S) (ev f.P) / ℓ)
    (fun f => valued_lattice.rel (ev r.S) (ev (.atom (.t r.z {f.ϖ} r.θ))) / ℓ)
    (fun f => D r.S f.P) (fun f => D r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (valued_lattice.rel (ev r.S) (ev (r.K T.o)) / ℓ) (D r.S (r.K T.o)) T.k δ δ
    (fun f hf => ⟨((hT.rule r hr).2.2 f hf).2, by linarith [((h_eta.2 f hf).2.2), hθ.1]⟩)
    (fun f hf => ⟨from_membership.le.trans (ha f hf).1, by linarith [(ha f hf).2, hτ2 f.ϖ]⟩)
    hd (fun f hf => ap _ (rule_premise_pair_in_list hr hf)) (fun f hf => ap _ (rule_atom_pair_in_list hr hf))
    (fun f hf => hD _ _) (fun f hf => hD _ _) (hD _ _)
    (ap _ (rule_primary_pair_in_list hr)) h_eta.1 hδ.le hδ.le
    (scaled_sum_inequality r.pl (fun f => a f * f.g) _ _ _ _ ℓ hℓ h_sum_filter)
  refine key.trans (add_le_add le_rfl ?_)
  have e1 : (r.pl.length : ℝ) * (δ * T.k) + ((r.pl.length : ℝ) * (2 * T.k) + T.k) * δ +
      (r.pl.length : ℝ) * (δ * T.k * 2 + 2 * T.k * (δ + δ)) = δ * (T.k * (9 * r.pl.length + 1)) := by ring
  have e2 : δ * (T.k * (10 * ((m : ℝ) + 1))) = 1 / T.k := by
    rw [h_det_eq_9]; field_simp
  rw [e1, ← e2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) transition_matrix_existence.le) hδ.le

theorem holds_sum_approximation_bounds (X : search_witness) : bad_point_implication_chain X := by
  intro hL hA hR T hT J y M hV
  have transition_matrix_existence : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have from_membership : (0 : ℝ) < 1 / T.k := one_div_pos.2 transition_matrix_existence
  have hV' : ∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i) := fun i => ⟨(hV i).1, (hV i).2.1⟩
  have left_kernel_of_one_minus_eps : Tendsto J atTop atTop := tendsto_atTop_mono (fun i => (hV i).1) tendsto_natCast_atTop_atTop
  have hτ2 : ∀ l, (T.τ l : ℝ) < 2 := fun l => lt_of_le_of_lt (hT.tau l).2 (by linarith)
  have hτ' : ∀ l, 0 < T.τ l ∧ T.τ l < 2 := fun l =>
    ⟨by exact_mod_cast lt_of_lt_of_le (by positivity) (hT.tau l).1, by exact_mod_cast hτ2 l⟩
  obtain ⟨W⟩ := hL (make_hyperfilter_from_tendsto J left_kernel_of_one_minus_eps T.n) T.dep T.τ hT.ne (fun l => hT.dep l) hτ'
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (T.rules.map fun r => r.pl.length).sum := ⟨_, rfl⟩
  obtain ⟨δ, h_det_eq_9⟩ : ∃ δ : ℝ, δ = 1 / (10 * T.k * T.k * (m + 1)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [h_det_eq_9]; positivity
  obtain ⟨s, hs⟩ := hA (make_hyperfilter_from_tendsto J left_kernel_of_one_minus_eps T.n) T.dep T.τ W T.k (swap_args_to_indexed_family y) (rule_pair_list T) δ hT.ne (fun l => hT.dep l)
    (fun l => (hτ' l).1) (eval_y_v_is_nonzero hT left_kernel_of_one_minus_eps hV') (all_pairs_degree_bounded hT) hδ
  have lead_neq_r := fun r (hr : r ∈ T.rules) => hR (make_hyperfilter_from_tendsto J left_kernel_of_one_minus_eps T.n) T.dep T.τ W s T.k (swap_args_to_indexed_family y) T.o T.small r hT.ne
    (fun l => hT.dep l) hτ' (eval_y_v_is_nonzero hT left_kernel_of_one_minus_eps hV') (eval_y_origin_is_zero hT hV') (eval_y_small_vertices_positive hT left_kernel_of_one_minus_eps hV') (hT.rule r hr).1
    (hT.rule r hr).2.1 (rule_weight_dichotomy hT hV' hr)
    (fun f hf => ⟨((hT.rule r hr).2.2 f hf).1, ((hT.rule r hr).2.2 f hf).2, rule_pl_coefficient_positive hT hV' hr hf,
      rule_pl_fin_property hT left_kernel_of_one_minus_eps hV' hr hf, lt_of_lt_of_le from_membership (rule_pl_depth_bounds hT left_kernel_of_one_minus_eps hV' hr hf).2.1,
      by linarith [(rule_pl_depth_bounds hT left_kernel_of_one_minus_eps hV' hr hf).2.2]⟩) (rule_pl_pairwise_separation hT left_kernel_of_one_minus_eps hV' hr)
  have hU : ∀ᶠ i in ((make_hyperfilter_from_tendsto J left_kernel_of_one_minus_eps T.n).U : Filter ℕ), ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      |negation_vector (y i r.z f.ϖ) / J i - (place_type_measure_minkowski_constructions.fin (G_toNat_extraction (swap_args_to_indexed_family y) r.z f.ϖ)).depth (make_hyperfilter_from_tendsto J left_kernel_of_one_minus_eps T.n)| ≤ δ := by
    refine filter_eventually_forall_list T.rules (P := fun r i => ∀ f ∈ r.pl,
      |negation_vector (y i r.z f.ϖ) / J i - (place_type_measure_minkowski_constructions.fin (G_toNat_extraction (swap_args_to_indexed_family y) r.z f.ϖ)).depth (make_hyperfilter_from_tendsto J left_kernel_of_one_minus_eps T.n)| ≤ δ) fun r hr => ?_
    refine filter_eventually_forall_list r.pl (P := fun f i =>
      |negation_vector (y i r.z f.ϖ) / J i - (place_type_measure_minkowski_constructions.fin (G_toNat_extraction (swap_args_to_indexed_family y) r.z f.ϖ)).depth (make_hyperfilter_from_tendsto J left_kernel_of_one_minus_eps T.n)| ≤ δ) fun f hf => ?_
    exact (Metric.tendsto_nhds.1 (rule_pl_depth_bounds hT left_kernel_of_one_minus_eps hV' hr hf).1 δ hδ).mono fun i hi => by
      rw [Real.dist_eq] at hi; exact hi.le
  have tendsto_eventually := (make_hyperfilter_from_tendsto J left_kernel_of_one_minus_eps T.n).fst_tendsto_ultrafilter_nat.eventually hU
  have hnd := (make_hyperfilter_from_tendsto J left_kernel_of_one_minus_eps T.n).nondivisibility_prime_subtype M (log_bounded_implies_summability M T.k fun i => (hV i).2.2.2)
    (Eventually.of_forall fun i => (hV i).2.2.1)
  have h_det_norm_lower_bound := (W.sigma_tendsto_at_top.const_mul_atTop s.ratio_pos_x).eventually_ge_atTop ((T.k : ℝ) + 1)
  obtain ⟨p, ⟨ℓ, hℓ, hp⟩, hd, exists_witness, aeval_homogeneous_scaling_span_integrality_transcendence, hbg⟩ := (hs.and (tendsto_eventually.and (hnd.and ((W.small s.N).and h_det_norm_lower_bound)))).exists
  have hN1 : (1 : ℝ) ≤ s.N * W.σ p := by linarith
  have hpk : (T.k : ℝ) + 1 ≤ ((p.2 : ℕ) : ℝ) := hbg.trans ((le_self_pow₀ hN1 three_ne_zero).trans aeval_homogeneous_scaling_span_integrality_transcendence)
  refine ⟨p.1, (p.2 : ℕ), ⟨p.2.2⟩, s.N * W.σ p, exists_witness, ?_, by linarith, aeval_homogeneous_scaling_span_integrality_transcendence, ?_⟩
  · have : (T.k : ℝ) < ((p.2 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  intro r hr
  exact rule_sum_approximation_bound hT hr (W.eval s (swap_args_to_indexed_family y)) (height_data_distance (p.2 : ℕ) T.dep (s.N * W.σ p) (y p.1)) (fun x x' => cross_term_bounded_by_one _ _ _ _ _ _)
    (fun f => (place_type_measure_minkowski_constructions.fin (G_toNat_extraction (swap_args_to_indexed_family y) r.z f.ϖ)).depth (make_hyperfilter_from_tendsto J left_kernel_of_one_minus_eps T.n)) (fun f => negation_vector (y p.1 r.z f.ϖ) / J p.1) hℓ hp
    (lead_neq_r r hr) (fun f hf => hd r hr f hf) (fun f hf => (rule_pl_depth_bounds hT left_kernel_of_one_minus_eps hV' hr hf).2) h_det_eq_9 hm

end bounded_height_framework.B
