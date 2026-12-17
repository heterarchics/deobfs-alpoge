import Proofs.germ_algebra_measurable
set_option autoImplicit false

namespace transcendence_bounded_freeness.small_height_approximation
open MvPolynomial Filter reduction_valuation_roth E291425 Matrix Topology
open scoped ENNReal
noncomputable section

theorem integrality_gluing {Q ι : Type} [Field Q] [Finite ι] (I : Ideal (MvPolynomial ι Q)) (e : ℕ) : ∃ (N : ℕ) (m : Fin N → MvPolynomial ι Q),
    (∀ l, (m l).IsHomogeneous e) ∧ (∀ a : Fin N → Q, ∑ l, C (a l) * m l ∈ I → a = 0) ∧
      ∀ G : MvPolynomial ι Q, G.IsHomogeneous e → ∃ a : Fin N → Q, ∑ l, C (a l) * m l - G ∈ I := by
  have : FiniteDimensional Q (homogeneousSubmodule ι Q e) := Submodule.finiteDimensional_of_le (S₂ := restrictTotalDegree ι Q e)
    fun G h => (mem_restrictTotalDegree _ _ _).2 (IsHomogeneous.totalDegree_le h)
  let B := Module.finBasis Q ((homogeneousSubmodule ι Q e).map (Ideal.Quotient.mkₐ Q I).toLinearMap)
  choose m h1 h2 using fun l => (B l).2
  have k : ∀ a : Fin _ → Q, (∑ l, a l • B l).1 = Ideal.Quotient.mkₐ Q I (∑ l, C (a l) * m l) := fun a => by
    simp only [Submodule.coe_sum, Submodule.coe_smul, ← h2, C_mul', map_sum, map_smul, AlgHom.toLinearMap_apply]
  exact ⟨_, m, h1, fun a q => _root_.funext (Fintype.linearIndependent_iff.1 B.linearIndependent a (Subtype.ext
    ((k a).trans (Ideal.Quotient.eq_zero_iff_mem.2 q)))), fun G h => ⟨_, Ideal.Quotient.eq.1 ((k _).symm.trans
      (congrArg Subtype.val (B.sum_repr ⟨_, G, h, rfl⟩)))⟩⟩
variable {σ : ultrafilter_limit_structure_reduction_valuation_roth} {D : full_data_transcendence_bounded_freeness σ} (A : auxiliary_data_transcendence_bounded_freeness D.J) (a : Fin 2)
abbrev valuation_ring_structure (D : full_data_transcendence_bounded_freeness σ) := Fin (D.M + 1) → σ.Q
def ψ (z : valuation_ring_structure D) (k : Fin (A.r a)) : σ.Q := aeval z (A.P a k)
def adjugate_matrix_from_b (y : ℕ → valuation_ring_structure D) : Matrix (Fin (A.r a)) (Fin (A.r a)) σ.Q := of fun l => ψ A a (y (l + 1))
def adjugate_times_eval (y : ℕ → valuation_ring_structure D) (i : Fin (A.r a)) (z : valuation_ring_structure D) : σ.Q := ((adjugate_matrix_from_b A a y).updateRow i (ψ A a z)).det
def approximation_from_matrix_structure_homogeneous_approximation_4 (y : ℕ → valuation_ring_structure D) (i j : Fin (A.r a)) (z : valuation_ring_structure D) : Fin 2 → σ.Q := ![adjugate_times_eval A a y i z * adjugate_times_eval A a y j (y 0), adjugate_times_eval A a y i (y 0) * adjugate_times_eval A a y j z]
theorem row_det_smul_homogeneity (y : ℕ → valuation_ring_structure D) (i) (c : σ.Q) (z : valuation_ring_structure D) : adjugate_times_eval A a y i (c • z) = c ^ (A.e + 1 + a) * adjugate_times_eval A a y i z := by
  rw [adjugate_times_eval, show ψ A a (c • z) = c ^ (A.e + 1 + a) • ψ A a z from _root_.funext fun k => eval_homogeneous_scaling_integral_nullstellensatz (A.hom a k) c z, det_updateRow_smul, adjugate_times_eval]
theorem det_equals_adjugate_entry (y : ℕ → valuation_ring_structure D) (i : Fin (A.r a)) (n : ℕ) :
    (of fun k : Fin (A.r a) => ψ A a (y (if k = i then n else k.1 + 1))).det = adjugate_times_eval A a y i (y n) :=
  congrArg det (Matrix.ext fun k l => by by_cases e : k = i <;> simp [adjugate_matrix_from_b, updateRow_apply, e])
theorem adjugate_cramer_identity (y : ℕ → valuation_ring_structure D) (z : valuation_ring_structure D) : (diagonal (fun i => (adjugate_times_eval A a y i (y 0))⁻¹) * (adjugate_matrix_from_b A a y)ᵀ.adjugate) *ᵥ ψ A a z =
    fun i => (adjugate_times_eval A a y i (y 0))⁻¹ * adjugate_times_eval A a y i z := by
  rw [← mulVec_mulVec, ← cramer_eq_adjugate_mulVec]
  funext i
  rw [mulVec_diagonal, cramer_transpose_apply]
  rfl
theorem vanishing_limit_criterion {v : Fin 2 → σ.Q} (h : ∀ t : ℕ, ∀ᶠ s in σ.U, weighted_sum_sieve_parameters_and_approximation (fun k => σ.rep (v k) s) ≤ 1 / ((t : ℝ) + 1) * σ.J s) : σ.norm_tuple v = 0 := by
  refine le_zero_iff.1 (ENNReal.le_of_forall_pos_le_add fun ε e _ => ?_)
  obtain ⟨t, u⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε from e)
  rw [ultrafilter_limit_structure_reduction_valuation_roth.norm_tuple]
  simpa [ultrafilter_limit_structure_reduction_valuation_roth.upper_density_J_eq_one] using σ.upper_density_comparison (p := 1) (g := σ.J) (C := 0) zero_le_one ε.coe_nonneg
    (((h t).and (σ.tendsto_coe_completion.eventually_ge_atTop 0)).mono fun s v =>
      (one_mul _).trans_le (v.1.trans ((mul_le_mul_of_nonneg_right u.le v.2).trans_eq (add_zero _).symm)))
theorem cross_product_zero_scaling {u v u' v' : σ.Q} (p : u ≠ 0) (q : v ≠ 0) (h : σ.norm_tuple ![u' * v, u * v'] = 0) : σ.norm_tuple ![u⁻¹ * u', v⁻¹ * v'] = 0 := by
  rw [← σ.conjugation_element_smul_zeta _ (mul_ne_zero p q), ← h]
  congr 1
  funext l
  fin_cases l <;> simp <;> field_simp
section
variable {T : Type} {y : (T → σ.Q) → ℕ → valuation_ring_structure D} {z : (T → σ.Q) → valuation_ring_structure D}
theorem psi_preserves_family (h : ∀ j, (fun x => z x j) ∈ germ_algebra_subalgebra σ T) (k) : (fun x => ψ A a (z x) k) ∈ germ_algebra_subalgebra σ T := by
  simpa only [ψ, aeval_map_algebraMap] using aeval_in_germ_algebra h (map (algebraMap D.E σ.Q) (A.P a k))
theorem bilinear_op_preserves_family (hy : ∀ n j, (fun x => y x n j) ∈ germ_algebra_subalgebra σ T) (h : ∀ j, (fun x => z x j) ∈ germ_algebra_subalgebra σ T) (i) :
    (fun x => adjugate_times_eval A a (y x) i (z x)) ∈ germ_algebra_subalgebra σ T := det_in_germ_algebra fun l k => by
  simp only [updateRow_apply]
  split_ifs
  exacts [psi_preserves_family A a h k, psi_preserves_family A a (hy _) k]
end
variable {K : ℕ → IntermediateField D.E σ.Q} (equiv_fin_to_finsupp : Monotone K) {y : ℕ → ℕ → valuation_ring_structure D}
  (h : ∀ l n, tale_point_data D.I K 0 (Nat.pair l n) (y l n) ∧ y l n ∈ D.P)
include equiv_fin_to_finsupp h
theorem det_ne_zero_2 (l : ℕ) {ν : Fin (A.r a) → ℕ} (i : Function.Injective ν) : (of fun k => ψ A a (y l (ν k))).det ≠ 0 := by
  have := det_of_aeval_nonzero (P := fun k => map (algebraMap D.E σ.Q) (A.P a k)) (τ := fun k => Nat.pair l (ν k)) equiv_fin_to_finsupp
    (fun _ _ e => i (Nat.pair_eq_pair.1 e).2) (fun k => (h l (ν k)).1)
    (fun k => ⟨mem_coeff_subring_iff.2 fun α => by rw [coeff_map]; exact (K 0).algebraMap_mem _, (A.hom a k).map _⟩) fun c q => _root_.funext fun k =>
      (Module.forall_dual_apply_eq_zero_iff D.E _).1 fun φ => Fintype.linearIndependent_iff.1 (A.ind a) (fun k => φ (c k))
        (((map_sum (Ideal.Quotient.mkₐ D.E D.J).toLinearMap _ _).trans (Finset.sum_congr rfl fun k _ =>
          (Ideal.Quotient.mkₐ D.E D.J).toLinearMap.map_smul (φ (c k)) (A.P a k))).symm.trans
          (Ideal.Quotient.eq_zero_iff_mem.2 (reduction_map_lift_addMonoidHom (D.rel_iff_char_equiv.2.ge q) φ))) k
  simp only [aeval_map_algebraMap] at this
  exact this
theorem bilinear_op_nonzero (l : ℕ) (i) {n : ℕ} (q : n = 0 ∨ A.r a < n) : adjugate_times_eval A a (y l) i (y l n) ≠ 0 :=
  (det_equals_adjugate_entry A a (y l) i n).symm.trans_ne <| det_ne_zero_2 A a equiv_fin_to_finsupp h l fun k k' e => by
    have := k.2
    have := k'.2
    by_cases u : k = i <;> by_cases v : k' = i <;> simp only [u, v, ite_true, ite_false] at e ⊢ <;> omega
theorem is_unit_of_is_unit_submodule {m : ℕ} (ν : Fin m → ℕ) : period_lift_condition D.J D.κ fun l : Fin m => y l (ν l) := by
  have := D.prime
  obtain ⟨f, b⟩ := algebraic_independence_from_prime_ideal D.dim D.hom (h 0 0).1.2.1 (h 0 0).1.2.2.1
  exact ⟨fun l => ⟨fun P q => (aeval_map_algebraMap σ.Q _ _).symm.trans ((h l (ν l)).1.2.1 _ q), 0, (h l (ν l)).1.2.2.1⟩,
    trdeg_adjoin_p_eq_card_mul (τ := fun l : Fin m => Nat.pair l (ν l)) equiv_fin_to_finsupp (fun _ _ e => Fin.ext (Nat.pair_eq_pair.1 e).1) (fun l => (h l (ν l)).1) D.dim D.hom D.rel_iff_char_equiv.2 b⟩
theorem sum_adjugate_product_bound (det : hypothesis_a) {C₀ : ℝ≥0∞} (c : C₀ ≠ ⊤) (p : ∀ m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q, C.det ≠ 0 ∧
    ∀ x : Fin m → valuation_ring_structure D, (∀ i, x i ∈ D.P) → period_lift_condition D.J D.κ x → σ.norm_tuple (C *ᵥ to_function (A.P a) x) ≤ C₀) (i j) {n : ℕ} (q : A.r a < n) :
    Tendsto (fun l => σ.norm_tuple (approximation_from_matrix_structure_homogeneous_approximation_4 A a (y l) i j (y l n))) atTop (𝓝 0) := by
  refine ENNReal.tendsto_atTop_zero_of_tsum_ne_top (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.natCast_ne_top (A.r a))) c) (ENNReal.tsum_le_of_sum_range_le (c := 2 * A.r a * C₀) fun m => ?_))
  obtain ⟨C, c0, p⟩ := p m
  let ν : Fin 2 × Fin (A.r a) → ℕ := fun t => if t = (0, i) then n else if t = (1, j) then 0 else t.2 + 1
  have e : ∀ k : Fin (A.r a), ν (0, k) = (if k = i then n else k.1 + 1) ∧ ν (1, k) = (if k = j then 0 else k.1 + 1) ∧
      ν (Equiv.swap (0, i) (1, j) (0, k)) = (if k = i then 0 else k.1 + 1) ∧
      ν (Equiv.swap (0, i) (1, j) (1, k)) = if k = j then n else k.1 + 1 := fun k =>
    ⟨by simp [ν], by simp [ν], by by_cases u : k = i <;> simp [ν, Equiv.swap_apply_def, u],
      by by_cases u : k = j <;> simp [ν, Equiv.swap_apply_def, u]⟩
  have := det σ _ m C (fun l t => ψ A a (y l (ν t))) (fun _ => Equiv.swap (0, i) (1, j)) C₀ c0 (fun l => by
    simp only [Fin.forall_fin_two, e, det_equals_adjugate_entry]
    exact ⟨⟨bilinear_op_nonzero A a equiv_fin_to_finsupp h l i (.inr q), bilinear_op_nonzero A a equiv_fin_to_finsupp h l i (.inl rfl)⟩, bilinear_op_nonzero A a equiv_fin_to_finsupp h l j (.inl rfl), bilinear_op_nonzero A a equiv_fin_to_finsupp h l j (.inr q)⟩)
    fun t => p _ (fun l => (h l _).2) (is_unit_of_is_unit_submodule equiv_fin_to_finsupp h fun l => ν (t l))
  simp only [Fin.prod_univ_two, e, det_equals_adjugate_entry] at this
  rwa [Finset.sum_range]
omit equiv_fin_to_finsupp h

set_option maxHeartbeats 400000 in
theorem chain_to_annihilation_holds : chain_to_annihilation := fun main_result_5_2 sat det main_composite_result_height_bounds σ D => by
  obtain ⟨A, C₀, c0, p⟩ := main_composite_result_height_bounds σ D
  choose N m m1 rho_inv_mul_eq_one implication_chain_14 using integrality_gluing D.I
  obtain ⟨K, z, equiv_fin_to_finsupp, var_index_eq, h⟩ := parametrized_family_existence (D := D) main_result_5_2 sat (Set.countable_range fun t : (Σ e, Fin (N e)) × (Fin (D.M + 1) →₀ ℕ) =>
    (m t.1.1 t.1.2).coeff t.2)
  let R := A.r 0 + A.r 1 + 1
  have hR : ∀ a n, A.r a < R + n := Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  let g : Bool → valuation_ring_structure D → valuation_ring_structure D := fun b x => cond b (primrec_fst_of_tuple D.F x) x
  obtain ⟨x, q⟩ := measurable_countable_intersection sat (S := fun (t : ℕ × ℕ) (x : ℕ × Fin (D.M + 1) → σ.Q) => (x.curry (R + t.1) ∈ D.P ∧
      ¬ (of fun (l : Fin (N t.1)) k => aeval (x.curry (R + l)) (m t.1 k)).det = 0) ∧ ∀ a, ¬ (adjugate_matrix_from_b A a x.curry).det = 0 ∧ ∀ i,
        ¬ adjugate_times_eval A a x.curry i (x.curry 0) = 0 ∧ ∀ b, ¬ adjugate_times_eval A a x.curry i (g b (x.curry (R + t.1))) = 0 ∧ ∀ j, ∀ᶠ s in σ.U,
          weighted_sum_sieve_parameters_and_approximation (fun k => σ.rep (approximation_from_matrix_structure_homogeneous_approximation_4 A a x.curry i j (g b (x.curry (R + t.1))) k) s) ≤ 1 / ((t.2 : ℝ) + 1) * σ.J s) (fun t => by
    have u : ∀ n j, (fun x : ℕ × Fin (D.M + 1) → σ.Q => x.curry n j) ∈ germ_algebra_subalgebra σ _ := fun n j => evaluation_in_germ_algebra (n, j)
    have v : ∀ b j, (fun x : ℕ × Fin (D.M + 1) → σ.Q => g b (x.curry (R + t.1)) j) ∈ germ_algebra_subalgebra σ _ :=
      Bool.forall_bool.2 ⟨u _, fun j => aeval_in_germ_algebra (u _) _⟩
    exact ((measurable_polyhedron_membership D.toexterior_clifford_module_structure (u _)).holds_for_and (zero_set_measurable_germ_algebra_measurable_vanishing (det_in_germ_algebra fun l k => aeval_in_germ_algebra (u _) _)).holds_for_neg).holds_for_and (.all fun a =>
      (zero_set_measurable_germ_algebra_measurable_vanishing (det_in_germ_algebra fun l k => psi_preserves_family A a (u _) k)).holds_for_neg.holds_for_and (.all fun i => (zero_set_measurable_germ_algebra_measurable_vanishing (bilinear_op_preserves_family A a u (u 0) i)).holds_for_neg.holds_for_and (.all fun b =>
        (zero_set_measurable_germ_algebra_measurable_vanishing (bilinear_op_preserves_family A a u (v b) i)).holds_for_neg.holds_for_and (.all fun j => measurable_of_germ_algebra_coords (Fin.forall_fin_two.2
          ⟨mul_mem (bilinear_op_preserves_family A a u (v b) i) (bilinear_op_preserves_family A a u (u 0) j), mul_mem (bilinear_op_preserves_family A a u (u 0) i) (bilinear_op_preserves_family A a u (v b) j)⟩)
            fun s w => weighted_sum_sieve_parameters_and_approximation w ≤ 1 / ((t.2 : ℝ) + 1) * σ.J s))))) fun s => by
    have h0 := fun l n => h (Nat.pair l n)
    refine (((eventually_all_finset s).2 fun t _ => ?_ : ∀ᶠ l in atTop, _).exists).elim fun l u =>
      ⟨Function.uncurry fun n => z (Nat.pair l n), u⟩
    simp only [Function.curry_uncurry]
    refine (Eventually.of_forall fun l => ⟨(h _).2, det_of_aeval_nonzero (τ := fun k : Fin (N t.1) => Nat.pair l (R + k)) equiv_fin_to_finsupp
      (fun _ _ e => Fin.ext (Nat.add_left_cancel (Nat.pair_eq_pair.1 e).2))
      (fun k => (h0 l (R + k)).1) (fun k => ⟨mem_coeff_subring_iff.2 fun α => var_index_eq ⟨(⟨_, k⟩, α), rfl⟩, m1 _ k⟩) (rho_inv_mul_eq_one _)⟩).and (eventually_all.2 fun a =>
        (Eventually.of_forall fun l => det_ne_zero_2 A a equiv_fin_to_finsupp h0 l fun _ _ e => Fin.ext (Nat.succ_injective e)).and (eventually_all.2 fun i =>
          (Eventually.of_forall fun l => bilinear_op_nonzero A a equiv_fin_to_finsupp h0 l i (.inl rfl)).and (eventually_all.2 fun b => ?_)))
    choose c c1 c2 using show ∀ n, ∃ c : σ.Q, c ≠ 0 ∧ tale_point_data D.I K 0 n (c • g b (z n)) ∧ c • g b (z n) ∈ D.P from fun n => by
      cases b
      exacts [⟨1, one_ne_zero, by rw [one_smul]; exact h n⟩, field_range_embedding main_result_5_2 (h n).1 (h n).2]
    let y : ℕ → ℕ → valuation_ring_structure D := fun l n => if n = R + t.1 then c (Nat.pair l n) • g b (z (Nat.pair l n)) else z (Nat.pair l n)
    have hy : ∀ l n, tale_point_data D.I K 0 (Nat.pair l n) (y l n) ∧ y l n ∈ D.P := fun l n => by
      simp only [y]
      split_ifs
      exacts [c2 _, h _]
    have e1 : ∀ l, adjugate_times_eval A a (y l) = adjugate_times_eval A a fun n => z (Nat.pair l n) := fun l => funext₂ fun i w => by
      rw [adjugate_times_eval, adjugate_times_eval, show adjugate_matrix_from_b A a (y l) = _ from congrArg of (_root_.funext fun k => congrArg (ψ A a) (ite_eq_right (by
        have := hR a t.1
        have : A.r a + 1 ≤ R := by fin_cases a <;> simp [R] <;> omega
        omega))), adjugate_matrix_from_b]
    have e2 : ∀ l, y l 0 = z (Nat.pair l 0) := fun l => ite_eq_right (by omega)
    have phi_preserves_sum_condition : ∀ l, y l (R + t.1) = _ := fun l => ite_eq_left rfl
    refine (Eventually.of_forall fun l => right_ne_zero_of_mul (by
      rw [← row_det_smul_homogeneity, ← phi_preserves_sum_condition, ← e1]; exact bilinear_op_nonzero A a equiv_fin_to_finsupp hy l i (.inr (hR a _)))).and (eventually_all.2 fun j =>
        ((sum_adjugate_product_bound A a equiv_fin_to_finsupp hy det c0 (p a) i j (hR a t.1)).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 Nat.one_div_pos_of_nat))).mono
          fun l u => σ.upper_density_bound_eventual (((σ.conjugation_element_smul_zeta _ (pow_ne_zero (A.e + 1 + a) (c1 (Nat.pair l (R + t.1))))).symm.trans
            (congrArg σ.norm_tuple ?_)).trans_lt u))
    simp [approximation_from_matrix_structure_homogeneous_approximation_4, e1, e2, phi_preserves_sum_condition, row_det_smul_homogeneity, mul_assoc, mul_left_comm]
  generalize x.curry = y at q
  refine ⟨A, fun a => diagonal (fun i => (adjugate_times_eval A a y i (y 0))⁻¹) * (adjugate_matrix_from_b A a y)ᵀ.adjugate, Set.range fun n => y (R + n), fun a => ?_,
    fun G e u v => by_contra fun w => v ?_, ?_⟩
  · rw [det_mul, det_diagonal, det_adjugate, det_transpose]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (((q 0).2 a).2 i).1) (pow_ne_zero _ ((q 0).2 a).1)
  · obtain ⟨c, u⟩ := implication_chain_14 e G u
    obtain rfl := eq_zero_of_mulVec_eq_zero (v := c) (q (e, 0)).1.2 (_root_.funext fun l => by
      have : aeval (y (R + l)) _ = 0 := (q (l, 0)).1.1.2.1 u
      rw [map_sub, show aeval (y (R + l)) G = 0 from not_not.1 fun n => w ⟨_, ⟨l, rfl⟩, n⟩] at this
      simpa [mulVec, dotProduct, mul_comm] using this)
    simpa using u
  rintro _ ⟨n, rfl⟩
  refine ⟨(q (n, 0)).1.1, fun a w u => ?_⟩
  obtain ⟨b, rfl⟩ : ∃ b, w = g b (y (R + n)) := u.elim (⟨false, ·⟩) (⟨true, ·⟩)
  have k := fun i => ((q (n, 0)).2 a).2 i
  exact (congrArg σ.norm_tuple (adjugate_cramer_identity A a y _)).trans (vanishing_pair_implies_vanishing_vector (fun i => mul_ne_zero (inv_ne_zero (k i).1) ((k i).2 b).1) fun i j =>
    cross_product_zero_scaling (k i).1 (k j).1 (vanishing_limit_criterion fun t => ((((q (n, t)).2 a).2 i).2 b).2 j))
end
end transcendence_bounded_freeness.small_height_approximation
