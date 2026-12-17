import Proofs.derivations_tau_algebraicity
import Proofs.submodule_valuation_bound
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.delta_integrality_discriminant.V
open reduction_valuation_roth Submodule Set Filter derivation_approximation_framework derivation_approximation_framework.valuation_submodule_bounds transcendence_bounded_freeness.dual_pair_separation.J
variable {Ω R κ ι : Type} [Field Ω] [Field R] [Algebra Ω R]
theorem one' (J : (κ → R) → R) {W Y : Finset R} (parameter_y_at_least_one : 1 ∈ Y) {M m q : ℕ} {x : Fin M → R} {A : Submodule Ω R}
    (hA : ∀ t u, t ≠ 0 → (∀ o : Option κ, t * o.elim 1 u ∈ range x) → t ^ q * J u ∈ A) (hx : ∀ a, a ∈ range x ↔ ∃ T ⊆ W, ∃ μ ∈ Y, (∏ w ∈ T, w) * μ = a) {s : R}
    (h : ∀ O : ValuationSubring R, (∀ c, algebraMap Ω R c ∈ O) → ∃ (u : κ → R) (a : R), a * J u ^ m = s ∧ (a ∈ O ∧ a ∈ W) ∧ ∀ i, u i ∈ O ∧ u i ∈ W) :
    ∀ᶠ N in atTop, span Ω {s} * span Ω (range x) ^ (N + m * q) ≤ A ^ m * span Ω (range x) ^ N := by
  classical
  let T := span Ω (range x) ^ (m * q + 1) ⊓ (A ^ m * span Ω (range x)).comap (LinearMap.mulLeft Ω s)
  have a := transcendence_bounded_freeness.dual_pair_separation.integral_closure_trace.vanishing_iff_common_zeros (T := T) (s := m * q + 1) (x := x) fun j => transcendence_bounded_freeness.dual_pair_separation.integral_closure_trace.one_2 _ inf_le_left fun O o _ => by
    obtain ⟨u, a, e, ha, hu⟩ := h O o
    obtain ⟨μ, h_mu_exists_2, neg_vec_mul_le_add⟩ := Y.exists_max_image O.valuation ⟨1, parameter_y_at_least_one⟩
    obtain ⟨T', t1, μ', m', t2⟩ := (hx _).1 (mem_range_self j)
    set t := (∏ w ∈ W.filter (· ∉ O), w) * μ with ht
    have t0 : t ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.2 fun w k z => (Finset.mem_filter.1 k).2 (z ▸ O.zero_mem)) fun z => by simpa [z] using neg_vec_mul_le_add 1 parameter_y_at_least_one
    have r1 : t ∈ range x := (hx _).2 ⟨_, Finset.filter_subset _ _, μ, h_mu_exists_2, rfl⟩
    have r2 : ∀ w, w ∈ O ∧ w ∈ W → t * w ∈ range x := fun w k => (hx _).2 ⟨insert w (W.filter (· ∉ O)),
      Finset.insert_subset k.2 (Finset.filter_subset _ _), μ, h_mu_exists_2, by rw [Finset.prod_insert fun l : w ∈ W.filter (· ∉ O) => (Finset.mem_filter.1 l).2 k.1, mul_assoc, mul_comm]⟩
    have real_inequality_convexity : ∀ o : Option κ, t * o.elim 1 u ∈ range x := fun o => by
      rcases o with _ | i
      · exact (mul_one t).symm ▸ r1
      · exact r2 _ (hu i)
    have zmod4_eval_ring_hom := hA t u t0 real_inequality_convexity
    refine ⟨t ^ (m * q + 1), ⟨pow_mem_pow _ (subset_span r1) _, ?_⟩, ?_⟩
    · show s * t ^ (m * q + 1) ∈ A ^ m * span Ω (range x)
      rw [show s * t ^ (m * q + 1) = (t ^ q * J u) ^ m * (t * a) by rw [← e]; ring]
      exact mul_mem_mul (pow_mem_pow _ zmod4_eval_ring_hom m) (subset_span (r2 a ha))
    · rw [map_pow, ← t2, ht, map_mul, map_mul]
      exact pow_le_pow_left' (mul_le_mul' (valuation_prod_subset_bound O t1) (neg_vec_mul_le_add _ m')) _
  obtain ⟨c, a⟩ := eventually_atTop.1 a
  refine eventually_atTop.2 ⟨c + 1, fun n k => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [show n + 1 + m * q = m * q + 1 + n by omega, pow_succ' (span Ω (range x)) n, ← mul_assoc]
  refine (mul_le_mul' le_rfl (a n (by omega))).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul' (mul_le.2 fun b hb v fatou_component => ?_) le_rfl
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hb
  rw [smul_mul_assoc]
  exact smul_mem _ _ fatou_component.2

theorem pair_satisfies {T V A S S' : Submodule Ω R} {N m c l J q : ℕ} (a : T * V ≤ S' ^ J * S ^ c) (p : S ^ c * V ^ (N + J * (l * q) + c * (m * q)) ≤ (A ^ m) ^ c * V ^ (N + J * (l * q)))
    (p' : S' ^ J * V ^ (N + J * (l * q)) ≤ (A ^ l) ^ J * V ^ N) : T * V ^ (N + (m * c + l * J) * q + 1) ≤ A ^ (m * c + l * J) * V ^ N := by
  rw [pow_succ', ← mul_assoc, show N + (m * c + l * J) * q = N + J * (l * q) + c * (m * q) by ring, pow_add A, pow_mul, pow_mul, mul_assoc (_ ^ c)]
  refine (mul_le_mul' a le_rfl).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul' le_rfl p).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul' le_rfl p'
variable [CharZero Ω] [Fintype κ] [DecidableEq κ] [Finite ι] {y : κ → R} {D : κ → Derivation Ω R R}
theorem frames (derivation_valuation_trivial_action_consequence : derivation_approximation_framework.derivation_trivial_action_derivation_approximation_framework) (teichmuller_rep_eval : tangent_space_structure y D) {m : ℕ} (m0 : 0 < m) (s : ι → R) (h : ∀ j, s j ∈ cubic_rational_function_identity D m) : ∃ W : Finset R, ∀ j (O : ValuationSubring R), (∀ c, algebraMap Ω R c ∈ O) →
    ∃ (u : κ → R) (a : R), a * wronskian_det_derivation_valuation_bounds_6 D u ^ m = s j ∧ (a ∈ O ∧ a ∈ W) ∧ ∀ i, u i ∈ O ∧ u i ∈ W := by
  choose U hU using fun j => transcendence_bounded_freeness.Val.finite_cover_valuation_subrings_valuation_lemmas (k := Ω) (fun (p : (κ → R) × R) O => p.2 * wronskian_det_derivation_valuation_bounds_6 D p.1 ^ m = s j ∧ p.2 ∈ O ∧ ∀ i, p.1 i ∈ O) fun O o => by
    obtain ⟨u, k, l⟩ := derivation_valuation_trivial_action_consequence Ω R teichmuller_rep_eval.fg κ y D teichmuller_rep_eval m m0 _ (pred_intersection_iff.1 (h j)) O o
    rw [one_mul, ← map_pow] at l
    obtain ⟨a, e⟩ := (O.valuation_le_iff _ _).1 l
    exact ⟨(u, a), insert a.1 (range u), (finite_range u).insert _, insert_subset a.2 (range_subset_iff.2 k),
      fun O' t => ⟨e, t (mem_insert _ _), fun i => t (mem_insert_of_mem _ (mem_range_self i))⟩⟩
  refine ⟨(finite_iUnion fun j => (U j).finite_toSet.biUnion fun p _ => (finite_range p.1).insert p.2).toFinset, fun j O o => ?_⟩
  obtain ⟨p, k, e, a, b⟩ := hU j O o
  exact ⟨p.1, p.2, e, ⟨a, (Finite.mem_toFinset _).2 (mem_iUnion.2 ⟨j, mem_biUnion k (.inl rfl)⟩)⟩, fun i => ⟨b i, (Finite.mem_toFinset _).2 (mem_iUnion.2 ⟨j, mem_biUnion k (.inr ⟨i, rfl⟩)⟩)⟩⟩
omit [CharZero Ω] in
theorem dependent_result {W W' Y : Finset R} (parameter_y_at_least_one : 1 ∈ Y) (w : W' ⊆ W) {M m : ℕ} {x : Fin M → R} (hx : ∀ a, a ∈ range x ↔ ∃ T ⊆ W, ∃ μ ∈ Y, (∏ w ∈ T, w) * μ = a) {s : ι → R}
    (h : ∀ j (O : ValuationSubring R), (∀ c, algebraMap Ω R c ∈ O) → ∃ (u : κ → R) (a : R), a * wronskian_det_derivation_valuation_bounds_6 D u ^ m = s j ∧ (a ∈ O ∧ a ∈ W') ∧ ∀ i, u i ∈ O ∧ u i ∈ W') :
    ∃ N, ∀ n ≥ N, ∀ l, span_of_images Ω s ^ l * span_of_images Ω x ^ (n + l * (m * (Fintype.card κ + 1))) ≤ (bounded_growth_witness Ω (D ·) x ^ m) ^ l * span_of_images Ω x ^ n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun j => one' (wronskian_det_derivation_valuation_bounds_6 D) parameter_y_at_least_one (q := Fintype.card κ + 1) (A := bounded_growth_witness Ω (D ·) x) (fun t u t0 r => by
    choose J left_kernel_of_one_minus_eps using r
    exact subset_span ⟨J, (congrArg (derivative_matrix_determinant (D ·)) (funext left_kernel_of_one_minus_eps)).trans (derivation_option_matrix_det_formula D t0 u)⟩) hx (m := m) (s := s j) fun O o =>
      let ⟨u, a, e, p, q⟩ := h j O o
      ⟨u, a, e, ⟨p.1, w p.2⟩, fun i => ⟨(q i).1, w (q i).2⟩⟩)
  refine ⟨N, fun n k l => submodule_power_inequality_iteration (fun n' k' => ?_) l⟩
  rw [show span_of_images Ω s = ⨆ j, span Ω {s j} from span_range_eq_iSup, Submodule.iSup_mul]
  exact iSup_le (hN n' (k.trans k'))
omit [CharZero Ω] [Finite ι] in
theorem span_power_commutes (g : R) (z : ι → R) (l : ℕ) {a : R} (h : a ∈ span Ω (range z) ^ l) : g ^ l * a ∈ span_of_images Ω (fun j => g * z j) ^ l := by
  refine pow_le_pow_left' (show span Ω {g} * span Ω (range z) ≤ _ from (span_mul_span Ω _ _).trans_le (span_mono ?_)) l
    ((mul_pow (span Ω {g}) (span Ω (range z)) l).ge (mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self g) l) h))
  rintro _ ⟨_, rfl, _, ⟨j, rfl⟩, rfl⟩
  exact ⟨j, rfl⟩
theorem main_existence_tower_height_degree_transfer (derivation_valuation_trivial_action_consequence : derivation_approximation_framework.derivation_trivial_action_derivation_approximation_framework) (sigma_tendsto_at_top : derivation_approximation_framework.height_reduction_statement) (teichmuller_rep_eval : tangent_space_structure y D) (z : ι → R) {l : ℕ} (le_E_j : 0 < l) {g : R} (degree_bound_s : g ≠ 0) (gt : GT.transcendence_basis_derivation_property Ω R) (h : ∀ a ∈ insert 1 (range z), g * a ∈ cubic_rational_function_identity D l) :
    ∃ e, ∀ J, ∃ (M : ℕ) (x : Fin M → R) (θ : R) (N : ℕ), noetherian_condition Ω y (D ·) x θ (e + l * J) N ∧ span Ω (insert 1 (range z)) ^ J ≤ span_of_images Ω x := by
  classical
  obtain ⟨Z₀, morphism_evaluation_at_points⟩ := id teichmuller_rep_eval.fg
  obtain ⟨m, m0, f, pair_zero_eq_encode_decode_state, hf⟩ := (sigma_tendsto_at_top Ω R teichmuller_rep_eval.fg κ y D teichmuller_rep_eval Z₀ Subtype.val).1 gt
  have main_conclusion_quotients_generate_valuation_conditions : IntermediateField.adjoin Ω (range (Subtype.val : Z₀ → R)) = ⊤ := by rw [← morphism_evaluation_at_points]; exact congrArg _ Subtype.range_coe
  have derivation_int_unique : range (Option.elim · 1 z) = insert 1 (range z) := Option.range_eq _
  obtain ⟨W₁, h₁⟩ := frames derivation_valuation_trivial_action_consequence teichmuller_rep_eval m0 (fun j : Option Z₀ => f * j.elim 1 Subtype.val) fun j => pred_intersection_iff.2 fun O d => mul_comm f _ ▸ (hf O d).smul (by
    refine mul_inv_le_one_of_le₀ ?_ zero_le
    rcases j with _ | j
    exacts [(map_one O.valuation).trans_le (height_one_le_derivation_approximation_framework _ _), valuation_le_height _ _ j])
  obtain ⟨W₂, h₂⟩ := frames derivation_valuation_trivial_action_consequence teichmuller_rep_eval le_E_j (fun j : Option ι => g * j.elim 1 z) fun j => h _ (derivation_int_unique.le ⟨j, rfl⟩)
  obtain ⟨W, period_matrix_col0, period_matrix_col1, weight_vector_root_height_bounds_3_3, torsion_setup_w_four_eq_zero⟩ : ∃ W : Finset R, (∀ i, y i ∈ W) ∧ Z₀ ⊆ W ∧ W₁ ⊆ W ∧ W₂ ⊆ W := ⟨Finset.univ.image y ∪ Z₀ ∪ (W₁ ∪ W₂), fun i => by simp,
    Finset.subset_union_right.trans Finset.subset_union_left, Finset.subset_union_left.trans Finset.subset_union_right, Finset.subset_union_right.trans Finset.subset_union_right⟩
  obtain ⟨M₀, x₀, -, r₀⟩ := (W.powerset.image fun T => ∏ w ∈ T, w).finite_toSet.fin_param
  obtain ⟨d, d0, hd⟩ := den (Z := span Ω (range fun j : Option Z₀ => j.elim 1 Subtype.val)) (subset_span ⟨none, rfl⟩) (fun i => subset_span ⟨some i, rfl⟩) main_conclusion_quotients_generate_valuation_conditions x₀
  obtain ⟨c, hc, c0⟩ := (hd.and (eventually_gt_atTop 0)).exists
  refine ⟨m * c, fun J => ?_⟩
  obtain ⟨Y, hY⟩ := (fg_span (R := Ω) ((finite_range z).insert 1)).pow J
  obtain ⟨M, x, -, rho_x_equals_T⟩ := ((finite_range x₀).image2 (· * ·) (insert 1 Y).finite_toSet).fin_param
  have hx : ∀ a, a ∈ range x ↔ ∃ T ⊆ W, ∃ μ ∈ insert 1 Y, (∏ w ∈ T, w) * μ = a := fun a => by
    rw [rho_x_equals_T, r₀]
    exact ⟨fun ⟨_, p, μ, q, e⟩ => let ⟨T, t, e'⟩ := Finset.mem_image.1 p; ⟨T, Finset.mem_powerset.1 t, μ, q, e' ▸ e⟩,
      fun ⟨T, t, μ, q, e⟩ => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_powerset.2 t), μ, q, e⟩⟩
  have parameter_y_at_least_one := Finset.mem_insert_self 1 Y
  have x1 : ∀ w ∈ W, w ∈ range x := fun w k => (hx w).2 ⟨{w}, Finset.singleton_subset_iff.2 k, 1, parameter_y_at_least_one, by simp⟩
  have C0prime_lower_bound : ∀ μ ∈ insert 1 Y, μ ∈ range x := fun μ k => (hx μ).2 ⟨∅, Finset.empty_subset _, μ, k, by simp⟩
  obtain ⟨N₁, c₁⟩ := dependent_result parameter_y_at_least_one weight_vector_root_height_bounds_3_3 hx h₁
  obtain ⟨N₂, c₂⟩ := dependent_result parameter_y_at_least_one torsion_setup_w_four_eq_zero hx h₂
  refine ⟨M, x, f ^ c * d * g ^ J, N₁ + N₂, ⟨insert_subset (C0prime_lower_bound 1 parameter_y_at_least_one) (range_subset_iff.2 fun i => x1 _ (period_matrix_col0 i)), top_le_iff.1 (main_conclusion_quotients_generate_valuation_conditions.ge.trans (IntermediateField.adjoin.mono _ _ _
    (range_subset_iff.2 fun i => x1 _ (period_matrix_col1 i.2)))), mul_ne_zero (mul_ne_zero (pow_ne_zero c pair_zero_eq_encode_decode_state) d0) (pow_ne_zero J degree_bound_s), Nat.add_pos_left (Nat.mul_pos m0 c0) _, ?_⟩,
    hY.ge.trans (span_mono fun μ k => C0prime_lower_bound μ (Finset.mem_insert_of_mem k))⟩
  have a : span Ω {f ^ c * d * g ^ J} * span_of_images Ω x ≤ span_of_images Ω (fun j : Option ι => g * j.elim 1 z) ^ J * span_of_images Ω (fun j : Option Z₀ => f * j.elim 1 Subtype.val) ^ c := by
    refine (span_mul_span Ω _ _).trans_le (span_le.2 ?_)
    rintro _ ⟨_, rfl, b, p, rfl⟩
    obtain ⟨_, ⟨i, rfl⟩, μ, q, rfl⟩ := rho_x_equals_T.le p
    have r : μ ∈ span Ω (range (Option.elim · 1 z)) ^ J := by
      rw [derivation_int_unique]
      rcases Finset.mem_insert.1 q with rfl | q
      exacts [by simpa only [one_pow] using pow_mem_pow (span Ω (insert 1 (range z))) (subset_span (.inl rfl)) J, hY.le (subset_span q)]
    show f ^ c * d * g ^ J * (x₀ i * μ) ∈ _
    rw [show f ^ c * d * g ^ J * (x₀ i * μ) = g ^ J * μ * (f ^ c * (d * x₀ i)) by ring]
    exact mul_mem_mul (span_power_commutes g _ J r) (span_power_commutes f _ c (hc i))
  exact pair_satisfies a (c₁ _ (by omega) c) (c₂ _ (by omega) J)
end transcendence_main_conjectures.delta_integrality_discriminant.V
