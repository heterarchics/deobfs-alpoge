module
public import Proofs.field_encoding_injectivity
public import Proofs.coefficient_map_divisibility
public import Proofs.basis_zmod_collision_bound

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant probabilistic_independence_bounds
open entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

private theorem ring_hom_well_defined_mod_ker {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {q : ℕ}
    (hq : ((q : ℕ) : O) ∈ RingHom.ker ι) {t t' : O} (h : basis_repr_to_zmod b q t = basis_repr_to_zmod b q t') : ι t = ι t' := by
  have h1 : basis_repr_to_zmod b q (t - t') = 0 := by
    have e := map_sub (encode_add_monoid_hom b q) t t'
    simp only [encode_hom_coe_apply] at e
    rw [e, h, sub_self]
  rw [coeff_eq_zero_iff_dvd] at h1
  have h2 : t - t' ∈ RingHom.ker ι :=
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq)) h1
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h2
  exact h2

private theorem ideal_span_implies_ker_membership {K : Type} [CommRing K] {ι : O →+* K} {π : O} {s : ℕ}
    (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) : π ∈ RingHom.ker ι ∧ ((s : ℕ) : O) ∈ RingHom.ker ι := by
  rw [← hπ]
  exact ⟨Ideal.subset_span (by simp), Ideal.subset_span (by simp)⟩

private theorem multiple_in_kernel {K : Type} [CommRing K] {ι : O →+* K} {s : ℕ} (hs : ((s : ℕ) : O) ∈ RingHom.ker ι)
    {N : ℕ} (hN : s ∣ N) : ((N : ℕ) : O) ∈ RingHom.ker ι := by
  obtain ⟨k, rfl⟩ := hN
  rw [Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ hs

private theorem mod_s_congruence_preserves_image {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {s : ℕ}
    (hs : ((s : ℕ) : O) ∈ RingHom.ker ι) {q q' : ℕ} {x : vec_mod_q D q} {l : vec_mod_q D q'}
    (hx : ∀ j, (((x j).val : ℕ) : ZMod s) = (((l j).val : ℕ) : ZMod s)) : ι (lift_vec_to_O b x) = ι (lift_vec_to_O b l) := by
  apply ring_hom_well_defined_mod_ker ι b hs
  funext j
  simp only [basis_repr_to_zmod, basis_repr_rounding, Int.cast_natCast]
  exact hx j

private theorem lift_scalar_mod_kernel {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (hq : ((q : ℕ) : O) ∈ RingHom.ker ι) (t : O) : ι (lift_vec_to_O b (basis_repr_to_zmod b q t)) = ι t :=
  ring_hom_well_defined_mod_ker ι b hq (coeff_reduction_divisor b _)

private theorem lift_additive_mod_kernel {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (hq : ((q : ℕ) : O) ∈ RingHom.ker ι) (x : vec_mod_q D q) (t : O) : ι (lift_vec_to_O b (add_basis_repr_to_zmod b x t)) = ι (lift_vec_to_O b x) + ι t := by
  rw [← map_add]
  apply ring_hom_well_defined_mod_ker ι b hq
  rw [coeff_reduction_divisor, encode_additive, coeff_reduction_divisor]
  rfl

def combine_lift_construction (b : Module.Basis D ℤ O) (π : O) (s N : ℕ) {N₁ ρ M : ℕ} (x : vec_mod_q D N₁) (r : vec_mod_q D ρ)
    (z : vec_mod_q D M) : vec_mod_q D N :=
  basis_repr_to_zmod b N (lift_vec_to_O b (add_basis_repr_to_zmod b x (π * lift_vec_to_O b r)) + (s : O) * lift_vec_to_O b z)

theorem combine_lift_preserves_image {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {π : O} {s N N₁ ρ M : ℕ}
    [NeZero N] [NeZero N₁] (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (hNM : N = s * M) (h_s_dvd_n1 : s ∣ N₁) {x : vec_mod_q D N₁}
    {l : vec_mod_q D N} (hx : ∀ j, (((x j).val : ℕ) : ZMod s) = (((l j).val : ℕ) : ZMod s)) (r : vec_mod_q D ρ)
    (z : vec_mod_q D M) : ι (lift_vec_to_O b (combine_lift_construction b π s N x r z)) = ι (lift_vec_to_O b l) := by
  obtain ⟨h_graded_reduction, hsk⟩ := ideal_span_implies_ker_membership hπ
  have h_cast_left := multiple_in_kernel hsk (show s ∣ N from ⟨M, hNM⟩)
  have multiple_in_kernel_2 := multiple_in_kernel hsk h_s_dvd_n1
  unfold combine_lift_construction
  rw [lift_scalar_mod_kernel ι b h_cast_left, map_add, map_mul, RingHom.mem_ker.mp hsk, zero_mul, add_zero,
    lift_additive_mod_kernel ι b multiple_in_kernel_2, map_mul, RingHom.mem_ker.mp h_graded_reduction, zero_mul, add_zero]
  exact mod_s_congruence_preserves_image ι b hsk hx

theorem combined_lift_independence {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {π : O}
    {s N N₁ ρ M : ℕ} [NeZero N] [NeZero N₁] [NeZero ρ] [NeZero M]
    (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (hNM : N = s * M) (h_s_dvd_n1 : s ∣ N₁) (h_lt_rho : s ∣ ρ)
    {L : product_finite_type → vec_mod_q D N} (hL : uniform_random_variable L) {X₁ : product_finite_type → vec_mod_q D N₁}
    (hX : ∀ ω j, (((X₁ ω j).val : ℕ) : ZMod s) = (((L ω j).val : ℕ) : ZMod s))
    {R : product_finite_type → vec_mod_q D ρ} {Z' : product_finite_type → vec_mod_q D M} (eval_eq_one : uniform_random_variable fun ω => (R ω, Z' ω)) {Δ : Type} {W : product_finite_type → Δ}
    (hW : Loc W) (hi : Indep (fun ω => (R ω, Z' ω)) (fun ω => (W ω, L ω, X₁ ω)))
    (h_bound_87 : Indep (fun ω => ι (lift_vec_to_O b (L ω))) W) :
    uniform_random_variable (fun ω => combine_lift_construction b π s N (X₁ ω) (R ω) (Z' ω)) ∧
      Indep (fun ω => combine_lift_construction b π s N (X₁ ω) (R ω) (Z' ω)) W := by
  classical
  obtain ⟨h_graded_reduction, hsk⟩ := ideal_span_implies_ker_membership hπ
  have h_cast_left := multiple_in_kernel hsk (show s ∣ N from ⟨M, hNM⟩)
  obtain ⟨K₀, hK₀⟩ := collision_probability_and_fiber_cardinality.fiber_card_constant_existence ι b hπ hNM h_s_dvd_n1 h_lt_rho (D := D)
  have hK : ∀ (x : vec_mod_q D N₁) (c : vec_mod_q D N),
      (Finset.univ.filter fun e : vec_mod_q D ρ × vec_mod_q D M => combine_lift_construction b π s N x e.1 e.2 = c).card =
        if ι (lift_vec_to_O b c) = ι (lift_vec_to_O b x) then K₀ else 0 := fun x c => hK₀ x c
  have hX₁ : Loc X₁ := hi.2.1.comp (fun p : Δ × vec_mod_q D N × vec_mod_q D N₁ => p.2.2)
  have deriv_integrable : ∀ ω, ι (lift_vec_to_O b (X₁ ω)) = ι (lift_vec_to_O b (L ω)) := fun ω => mod_s_congruence_preserves_image ι b hsk (hX ω)
  have key : ∀ (c : vec_mod_q D N) (w : Δ),
      probability_x (fun ω => combine_lift_construction b π s N (X₁ ω) (R ω) (Z' ω) = c ∧ W ω = w) =
        (K₀ : ℝ) / Fintype.card (vec_mod_q D ρ × vec_mod_q D M) * probability_x (fun ω => ι (lift_vec_to_O b (L ω)) = ι (lift_vec_to_O b c)) *
          probability_x (fun ω => W ω = w) := by
    intro c w
    have e1 := indep_expectation_decomposition eval_eq_one hi (fun (shifted_argument : Δ × vec_mod_q D N × vec_mod_q D N₁) (e : vec_mod_q D ρ × vec_mod_q D M) =>
      combine_lift_construction b π s N shifted_argument.2.2 e.1 e.2 = c ∧ shifted_argument.1 = w)
    simp only at e1
    rw [e1, Fintype.expect_eq_sum_div_card]
    have e2 : ∀ e : vec_mod_q D ρ × vec_mod_q D M, probability_x (fun ω => combine_lift_construction b π s N (X₁ ω) e.1 e.2 = c ∧ W ω = w) =
        ∑ x : vec_mod_q D N₁, if combine_lift_construction b π s N x e.1 e.2 = c then probability_x (fun ω => W ω = w ∧ X₁ ω = x) else 0 := by
      intro e
      have hA : Loc fun ω => combine_lift_construction b π s N (X₁ ω) e.1 e.2 = c ∧ W ω = w :=
        (hX₁.shifted_pair hW).comp (fun p => combine_lift_construction b π s N p.1 e.1 e.2 = c ∧ p.2 = w)
      rw [prob_law_total hA hX₁ (s := Finset.univ) (fun _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · exact independent_family_measure.probability_congr fun ω => ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨by rw [h.2]; exact hx, h.1⟩, h.2⟩⟩
      · exact probability_of_false_event fun ω h => hx (by rw [← h.2]; exact h.1.1)
    simp_rw [e2]
    rw [Finset.sum_comm]
    have eval_rename_sum_inr_eq_aeval_map : ∀ x : vec_mod_q D N₁, (∑ e : vec_mod_q D ρ × vec_mod_q D M,
        if combine_lift_construction b π s N x e.1 e.2 = c then probability_x (fun ω => W ω = w ∧ X₁ ω = x) else 0) =
          if ι (lift_vec_to_O b c) = ι (lift_vec_to_O b x) then (K₀ : ℝ) * probability_x (fun ω => W ω = w ∧ X₁ ω = x) else 0 := by
      intro x
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hK x c]
      split_ifs <;> simp
    simp_rw [eval_rename_sum_inr_eq_aeval_map]
    have hA' : Loc fun ω => ι (lift_vec_to_O b (L ω)) = ι (lift_vec_to_O b c) ∧ W ω = w :=
      (hL.1.shifted_pair hW).comp (fun p => ι (lift_vec_to_O b p.1) = ι (lift_vec_to_O b c) ∧ p.2 = w)
    have bounded_rational_projection_from_linear_map : (∑ x : vec_mod_q D N₁, if ι (lift_vec_to_O b c) = ι (lift_vec_to_O b x) then (K₀ : ℝ) * probability_x (fun ω => W ω = w ∧ X₁ ω = x)
        else 0) = K₀ * probability_x (fun ω => ι (lift_vec_to_O b (L ω)) = ι (lift_vec_to_O b c) ∧ W ω = w) := by
      rw [prob_law_total hA' hX₁ (s := Finset.univ) (fun _ => Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · congr 1
        refine independent_family_measure.probability_congr fun ω => ⟨fun h => ⟨⟨?_, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
        rw [← deriv_integrable ω, h.2]
        exact hx.symm
      · have h0 : probability_x (fun ω => (ι (lift_vec_to_O b (L ω)) = ι (lift_vec_to_O b c) ∧ W ω = w) ∧ X₁ ω = x) = 0 :=
          probability_of_false_event fun ω h => hx (by rw [← h.2, deriv_integrable ω]; exact h.1.1.symm)
        rw [h0, mul_zero]
    rw [bounded_rational_projection_from_linear_map]
    have bounded_height_and_index_main_implication := indep_joint_probability h_bound_87 (fun k => k = ι (lift_vec_to_O b c)) w
    rw [bounded_height_and_index_main_implication]
    ring
  have h_local_analytic_frac : Loc fun ω => combine_lift_construction b π s N (X₁ ω) (R ω) (Z' ω) :=
    (hX₁.shifted_pair eval_eq_one.1).comp (fun p => combine_lift_construction b π s N p.1 p.2.1 p.2.2)
  obtain ⟨sigma_mem_W_iff, h_log_sum_bound_2⟩ := local_variable_finite_range hW
  have analytic_continuation_bound_instance : ∀ c : vec_mod_q D N, probability_x (fun ω => combine_lift_construction b π s N (X₁ ω) (R ω) (Z' ω) = c) =
      (K₀ : ℝ) / Fintype.card (vec_mod_q D ρ × vec_mod_q D M) * probability_x (fun ω => ι (lift_vec_to_O b (L ω)) = ι (lift_vec_to_O b c)) := by
    intro c
    have hA : Loc fun ω => combine_lift_construction b π s N (X₁ ω) (R ω) (Z' ω) = c := h_local_analytic_frac.comp (fun d => d = c)
    rw [prob_law_total hA hW h_log_sum_bound_2]
    simp_rw [key]
    rw [← Finset.mul_sum, prob_sums_to_one hW h_log_sum_bound_2, mul_one]
  have bound_add_diophantine_approximation_bounds_7 : ∀ a a' : vec_mod_q D N, ι (lift_vec_to_O b (a + a')) = ι (lift_vec_to_O b a) + ι (lift_vec_to_O b a') := by
    intro a a'
    rw [← map_add]
    apply ring_hom_well_defined_mod_ker ι b h_cast_left
    rw [coeff_reduction_divisor, encode_additive, coeff_reduction_divisor, coeff_reduction_divisor]
  have h0 : ι (lift_vec_to_O b (0 : vec_mod_q D N)) = 0 := by
    have := bound_add_diophantine_approximation_bounds_7 0 0
    rw [add_zero] at this
    linear_combination -this
  have fib : ∀ c : vec_mod_q D N, (Finset.univ.filter fun l : vec_mod_q D N => ι (lift_vec_to_O b l) = ι (lift_vec_to_O b c)).card =
      (Finset.univ.filter fun l : vec_mod_q D N => ι (lift_vec_to_O b l) = ι (lift_vec_to_O b (0 : vec_mod_q D N))).card := by
    intro c
    refine Finset.card_bij' (fun l _ => l - c) (fun l _ => l + c) ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      have := bound_add_diophantine_approximation_bounds_7 (l - c) c
      rw [sub_add_cancel] at this
      linear_combination hl - this - h0
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      linear_combination bound_add_diophantine_approximation_bounds_7 l c + hl + h0
    · intro l _
      exact sub_add_cancel l c
    · intro l _
      exact add_sub_cancel_right l c
  have hpr : ∀ c : vec_mod_q D N, probability_x (fun ω => ι (lift_vec_to_O b (L ω)) = ι (lift_vec_to_O b c)) =
      probability_x (fun ω => ι (lift_vec_to_O b (L ω)) = ι (lift_vec_to_O b (0 : vec_mod_q D N))) := by
    intro c
    have ha := loc_expectation_finite_sum hL.1 (fun l => ι (lift_vec_to_O b l) = ι (lift_vec_to_O b c)) (s := Finset.univ) (fun _ => Finset.mem_univ _)
    have hb := loc_expectation_finite_sum hL.1 (fun l => ι (lift_vec_to_O b l) = ι (lift_vec_to_O b (0 : vec_mod_q D N))) (s := Finset.univ)
      (fun _ => Finset.mem_univ _)
    rw [ha, hb]
    simp_rw [hL.2]
    rw [Finset.sum_const, Finset.sum_const, fib c]
  have hκ : ∀ c : vec_mod_q D N, probability_x (fun ω => combine_lift_construction b π s N (X₁ ω) (R ω) (Z' ω) = c) =
      1 / Fintype.card (vec_mod_q D N) := by
    have cubic_diophantine_bound_for_helper_fn : ∀ c : vec_mod_q D N, probability_x (fun ω => combine_lift_construction b π s N (X₁ ω) (R ω) (Z' ω) = c) =
        probability_x (fun ω => combine_lift_construction b π s N (X₁ ω) (R ω) (Z' ω) = 0) := fun c => by rw [analytic_continuation_bound_instance, analytic_continuation_bound_instance, hpr c]
    have hsum := prob_sums_to_one h_local_analytic_frac (s := Finset.univ) (fun _ => Finset.mem_univ _)
    simp_rw [cubic_diophantine_bound_for_helper_fn] at hsum
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    intro c
    rw [cubic_diophantine_bound_for_helper_fn c]
    have hpos : (0 : ℝ) < Fintype.card (vec_mod_q D N) := by exact_mod_cast Fintype.card_pos
    field_simp
    linarith
  refine ⟨⟨h_local_analytic_frac, hκ⟩, h_local_analytic_frac, hW, fun c w => ?_⟩
  rw [key, analytic_continuation_bound_instance]

theorem lift_disagreement_bound (b : Module.Basis D ℤ O) (π : O) {s N N₁ ρ M : ℕ} [NeZero N] [NeZero N₁] [NeZero M]
    (hNM : N = s * M) (h_s_dvd_n1 : s ∣ N₁) {X₁ : product_finite_type → vec_mod_q D N₁} {R : product_finite_type → vec_mod_q D ρ} {Z' : product_finite_type → vec_mod_q D M}
    (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z') (hi : Indep Z' fun ω => (X₁ ω, R ω)) :
    probability_x (fun ω => lift_vec_to_O b (combine_lift_construction b π s N (X₁ ω) (R ω) (Z' ω)) ≠
      lift_vec_to_O b (add_basis_repr_to_zmod b (X₁ ω) (π * lift_vec_to_O b (R ω))) + (s : O) * lift_vec_to_O b (Z' ω)) ≤ Fintype.card D * (N₁ : ℝ) / N :=
  collision_probability_and_fiber_cardinality.collision_probability_bound_collision_probability_and_fiber_cardinality b hNM h_s_dvd_n1 one_point_weighted_sum_probabilistic_independence_bounds
    (indep_of_measurable_left hi fun ω ω' h => by obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2])

end additive_combinatorics_sieve.Field
