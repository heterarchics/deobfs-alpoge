import Proofs.matrix_norm_bounds_4

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.X
open Matrix Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] (S : full_setup_structure p) {κ κ' type_var : Type} {r : ℝ}
theorem trace_of_norm_expansion [Fintype κ] [DecidableEq κ] {M : Matrix κ' κ ℚ_[p]} (h : seminorm_structure r M) : seminorm_structure r (S.up M) := fun i j => by
  simpa [full_setup_structure.up] using h i j
theorem up_mul_of_injective [Fintype κ'] (M : Matrix type_var κ' ℚ_[p]) (N : Matrix κ' κ ℚ_[p]) : S.up (M * N) = S.up M * S.up N := Matrix.map_mul
theorem trivial_intersection [DecidableEq κ] : S.up (1 : Matrix κ κ ℚ_[p]) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem up_sub (M N : Matrix κ' κ ℚ_[p]) : S.up (M - N) = S.up M - S.up N := by ext i j; simp [full_setup_structure.up]
theorem up_map_a_eq_up (g : S.G) (M : Matrix κ' κ ℚ_[p]) : (S.up M).map (S.a g) = S.up M := by ext i j; simp [full_setup_structure.up]
theorem map_mul_distrib [Fintype κ'] (g : S.G) (M : Matrix type_var κ' S.Λ) (N : Matrix κ' κ S.Λ) :
    (M * N).map (S.a g) = M.map (S.a g) * N.map (S.a g) := by ext i j; simp [Matrix.mul_apply]
theorem map_map_comp_p_adic_norm_convergence (g h : S.G) (M : Matrix κ' κ S.Λ) : (M.map (S.a h)).map (S.a g) = M.map (S.a (g * h)) := by ext i j; simp
theorem map_a_one_eq_id (M : Matrix κ' κ S.Λ) : M.map (S.a 1) = M := by ext i j; simp
theorem map_a_one_matrix_id [DecidableEq κ] (g : S.G) : (1 : Matrix κ κ S.Λ).map (S.a g) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem map_sub_distrib (g : S.G) (M N : Matrix κ' κ S.Λ) : (M - N).map (S.a g) = M.map (S.a g) - N.map (S.a g) := by ext i j; simp
variable {S} {ζ : ℕ → S.Λ} {A : Subalgebra ℚ_[p] S.Λ} (T : S.hypotheses_structure_linearization_hypotheses ζ A)
include T
theorem map_preserves_approximation (g : S.G) {M : Matrix κ' κ S.Λ} (h : seminorm_structure r M) : seminorm_structure r (M.map (S.a g)) := map _ (fun x => (T.iso g x).le) h
theorem exists_common_refinement {ι : Type} [Finite ι] (F : ι → Subgroup S.G) (hF : ∀ i, F i ∈ S.𝒪) {N : Subgroup S.G} (hN : N ∈ S.𝒪) :
    ∃ N' ∈ S.𝒪, N' ≤ N ∧ ∀ i, N' ≤ F i := by
  classical
  have := Fintype.ofFinite ι
  have : ∀ t : Finset ι, ∃ N' ∈ S.𝒪, N' ≤ N ∧ ∀ i ∈ t, N' ≤ F i := fun t => by
    induction t using Finset.induction_on with
    | empty => exact ⟨N, hN, le_rfl, by simp⟩
    | insert a t _ ih =>
      obtain ⟨N', h1, h2, h3⟩ := ih
      obtain ⟨N'', h4, h5⟩ := (T.top_divides_y0 N' h1).2.2.1 _ (hF a)
      refine ⟨N'', h4, (h5.trans inf_le_left).trans h2, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact h5.trans inf_le_right
      · exact (h5.trans inf_le_left).trans (h3 i hi)
  obtain ⟨N', a, b, c⟩ := this Finset.univ
  exact ⟨N', a, b, fun i => c i (Finset.mem_univ i)⟩
theorem root_map_cont_diff [Finite κ] [Finite κ'] (M : Matrix κ' κ S.Λ) {ε : ℝ} (e : 0 < ε) {N : Subgroup S.G} (hN : N ∈ S.𝒪) :
    ∃ N' ∈ S.𝒪, N' ≤ N ∧ ∀ g ∈ N', seminorm_structure ε (M.map (S.a g) - M) := by
  have : ∀ i : κ' × κ, ∃ N' ∈ S.𝒪, ∀ g ∈ N', ‖S.a g (M i.1 i.2) - M i.1 i.2‖ ≤ ε := fun i => by
    obtain ⟨y, hy, d⟩ := T.submatrix_2.1.exists_dist_lt (M i.1 i.2) e
    obtain ⟨N', h1, h2⟩ := (T.submatrix_2.2 y hy).2
    refine ⟨N', h1, fun g hg => ?_⟩
    rw [dist_eq_norm] at d
    have : S.a g (M i.1 i.2) - M i.1 i.2 = S.a g (M i.1 i.2 - y) + -(M i.1 i.2 - y) := by rw [map_sub, h2 g hg]; ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [T.iso]; exact d.le) (by rw [norm_neg]; exact d.le))
  choose F h1 h2 using this
  obtain ⟨N', a, b, c⟩ := exists_common_refinement T F h1 hN
  exact ⟨N', a, b, fun g hg i j => h2 (i, j) g (c (i, j) hg)⟩
theorem torus_integral [Fintype κ] [DecidableEq κ] {ρ : S.G → Matrix κ κ ℚ_[p]} (hc : S.partition_data ρ) {N : Subgroup S.G} (hN : N ∈ S.𝒪)
    (hm : S.is_homomorphism_on N ρ) (h1 : ∀ g ∈ N, seminorm_structure 1 (ρ g)) (B : Matrix κ κ S.Λ) (hB : seminorm_structure 1 B) {δ ε : ℝ} (d0 : 0 ≤ δ) (e0 : 0 < ε)
    (h : ∀ g ∈ N ⊓ S.χ.ker, seminorm_structure δ (S.up (ρ g) * B.map (S.a g) - B)) :
    ∃ B', seminorm_structure (p * δ) (B' - B) ∧ ∀ g ∈ N ⊓ S.χ.ker, seminorm_structure (p * ε) (S.up (ρ g) * B'.map (S.a g) - B') := by
  classical
  obtain ⟨transfer_property_hensel_lift_isometry_admissibility, ha, ha'⟩ := hc ε e0
  obtain ⟨sc_reaches_class, hb, hb'⟩ := (T.top_divides_y0 N hN).2.2.1 transfer_property_hensel_lift_isometry_admissibility ha
  obtain ⟨M, hM, hM1, hM2⟩ := root_map_cont_diff T B e0 hb
  have degree_d_poly_rep : M ≤ N := hM1.trans (hb'.trans inf_le_left)
  let act : S.G → Matrix κ κ S.Λ → Matrix κ κ S.Λ := fun g X => S.up (ρ g) * X.map (S.a g)
  have am : ∀ g ∈ N, ∀ g' ∈ N, ∀ X, act (g * g') X = act g (act g' X) := fun g hg g' hg' X => by
    simp only [act, map_mul_distrib, up_map_a_eq_up, map_map_comp_p_adic_norm_convergence, hm.2 g hg g' hg', up_mul_of_injective, Matrix.mul_assoc]
  have submatrix_2 : ∀ g ∈ N, ∀ k ∈ M, seminorm_structure ε (act g B - act (g * k) B) := fun g hg k hk => by
    have e : act g B - act (g * k) B = -(S.up (ρ g) * (S.up (ρ k - 1) * B.map (S.a k) + (B.map (S.a k) - B)).map (S.a g)) := by
      rw [am g hg k (degree_d_poly_rep hk), up_sub, trivial_intersection, Matrix.sub_mul, Matrix.one_mul, sub_add_sub_cancel, map_sub_distrib, Matrix.mul_sub, neg_sub]
    rw [e]
    exact neg_2 (matrix_entrywise_bound_mul_left_unit e0.le (trace_of_norm_expansion S (h1 g hg)) (map_preserves_approximation T g (add (matrix_entrywise_bound_mul_right_unit e0.le
      (trace_of_norm_expansion S (ha' k ((hM1.trans (hb'.trans inf_le_right)) hk))) (map_preserves_approximation T k hB)) (hM2 k hk))))
  obtain ⟨n₀, x₀, y₀, α, hα, -, tr⟩ := T.bas M hM
  obtain ⟨-, fα, nα⟩ := hα α (Or.inl rfl)
  have := (T.top_divides_y0 N hN).1
  have valuation_of_prime_power_times_element := (T.top_divides_y0 M hM).1
  have := (T.top_divides_y0 M hM).2.1
  have := Fintype.ofFinite (S.χ.ker ⧸ M.subgroupOf S.χ.ker)
  rw [finsum_eq_sum_of_fintype] at tr
  have ad_scaling_real_extended : ∀ x : S.G ⧸ N, ∃ s : S.G, (∃ h ∈ S.χ.ker, (h : S.G ⧸ N) = x) → s ∈ S.χ.ker ∧ (s : S.G ⧸ N) = x := fun x => by
    by_cases e : ∃ h ∈ S.χ.ker, (h : S.G ⧸ N) = x
    · obtain ⟨s, hs⟩ := e; exact ⟨s, fun _ => hs⟩
    · exact ⟨1, fun e' => (e e').elim⟩
  choose rep hr using ad_scaling_real_extended
  let n : S.G → S.G := fun h => h * (rep h)⁻¹
  have hn : ∀ h ∈ S.χ.ker, n h ∈ N ⊓ S.χ.ker := fun h hh => by
    obtain ⟨a, b⟩ := hr h ⟨h, hh, rfl⟩
    refine ⟨?_, S.χ.ker.mul_mem hh (S.χ.ker.inv_mem a)⟩
    refine (QuotientGroup.eq_one_iff (N := N) _).1 ?_
    simp [n, b]
  have w : ∀ g, ‖S.a g α‖ ≤ p := fun g => by rw [T.iso]; exact nα
  let F : (S.χ.ker ⧸ M.subgroupOf S.χ.ker) → Matrix κ κ S.Λ := fun c => S.a c.out.1 α • act (n c.out.1) B
  refine ⟨∑ c, F c, ?_, fun g hg => ?_⟩
  · have : ∑ c, F c - B = ∑ c : S.χ.ker ⧸ M.subgroupOf S.χ.ker, S.a c.out.1 α • (act (n c.out.1) B - B) := by
      simp only [F, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, tr, one_smul]
    rw [this]
    exact height_sum_le_bounded_arithmetic_instances_3 _ _ (by positivity) fun c _ => smul (w _) (h _ (hn _ c.out.2))
  · have e1 : S.up (ρ g) * (∑ c, F c).map (S.a g) = ∑ c : S.χ.ker ⧸ M.subgroupOf S.χ.ker,
        S.a (g * c.out.1) α • act (g * n c.out.1) B := by
      have : (∑ c, F c).map (S.a g) = ∑ c : S.χ.ker ⧸ M.subgroupOf S.χ.ker,
          S.a (g * c.out.1) α • (act (n c.out.1) B).map (S.a g) := by
        ext i j; simp [F, Matrix.sum_apply]
      rw [this, Matrix.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [Matrix.mul_smul, am g hg.1 _ (hn _ c.out.2).1]
    rw [e1, ← Equiv.sum_comp (MulAction.toPerm (⟨g, hg.2⟩ : S.χ.ker)) F, ← Finset.sum_sub_distrib]
    refine height_sum_le_bounded_arithmetic_instances_3 _ _ (by positivity) fun c _ => ?_
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (M.subgroupOf S.χ.ker) ((⟨g, hg.2⟩ : S.χ.ker) * c.out)
    have w_fintype_var : k.1.1 ∈ M := k.2
    have e2 : ((MulAction.toPerm (⟨g, hg.2⟩ : S.χ.ker) c).out : S.G) = g * c.out.1 * k.1.1 := by
      have : MulAction.toPerm (⟨g, hg.2⟩ : S.χ.ker) c = QuotientGroup.mk ((⟨g, hg.2⟩ : S.χ.ker) * c.out) := by
        conv_lhs => rw [← QuotientGroup.out_eq' c]
        rfl
      rw [this, hk]; rfl
    have g_inverse_lipschitz : ((g * c.out.1 * k.1.1 : S.G) : S.G ⧸ N) = (c.out.1 : S.G) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff g).2 hg.1,
        (QuotientGroup.eq_one_iff k.1.1).2 (degree_d_poly_rep w_fintype_var), one_mul, mul_one]
    have eventually_property_c_at_top : n (g * c.out.1 * k.1.1) = g * n c.out.1 * (rep (c.out.1 : S.G) * k.1.1 * (rep (c.out.1 : S.G))⁻¹) := by
      simp only [n, g_inverse_lipschitz]; group
    have bounded_height_and_index_main_implication : S.a (g * c.out.1 * k.1.1) α = S.a (g * c.out.1) α := by
      rw [map_mul S.a (g * c.out.1), AlgEquiv.mul_apply, fα _ ⟨w_fintype_var, k.1.2⟩]
    simp only [F]
    rw [e2, eventually_property_c_at_top, bounded_height_and_index_main_implication, ← smul_sub]
    exact smul (w _) (submatrix_2 _ (N.mul_mem hg.1 (hn _ c.out.2).1) _ (valuation_of_prime_power_times_element.conj_mem _ w_fintype_var _))
omit T in
theorem one_plus_re_sq_inv : main_conjugation_result := by
  intro p _ S ζ A _ T κ _ _ ρ hc N hN r hm height_zero_real ad_scaling_real_extended hr
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  have r1 : r ≤ 1 := by nlinarith
  have b : ∀ g ∈ N ⊓ S.χ.ker, seminorm_structure r (S.up (ρ g) * (1 : Matrix κ κ S.Λ).map (S.a g) - 1) := fun g hg => by
    rw [map_a_one_matrix_id, Matrix.mul_one, ← trivial_intersection S, ← up_sub]; exact trace_of_norm_expansion S (hr g hg.1)
  rcases height_zero_real.eq_or_lt with rfl | rho_preserves_integral_subring
  · exact ⟨1, by simpa using integrable_zero_2 le_rfl, fun g hg => sub_eq_zero.1 (injectivity_outside_I fun ε e => mono (b g hg) e.le)⟩
  let P : ℕ → Matrix κ κ S.Λ → Prop := fun n B => seminorm_structure (r * p) (B - 1) ∧
    ∀ g ∈ N ⊓ S.χ.ker, seminorm_structure (r * (1 / 2) ^ n) (S.up (ρ g) * B.map (S.a g) - B)
  have st : ∀ n B, P n B → ∃ B', P (n + 1) B' ∧ seminorm_structure (p * r * (1 / 2) ^ n) (B' - B) := fun n B h => by
    obtain ⟨B', a, c⟩ := torus_integral T hc hN hm (fun g hg => Z_satisfies_relation r1 (hr g hg)) B (Z_satisfies_relation ad_scaling_real_extended.le h.1) (ε := r * (1 / 2) ^ (n + 1) / p)
      (by positivity) (by positivity) h.2
    refine ⟨B', ⟨?_, fun g hg => mono (c g hg) (le_of_eq (by field_simp))⟩, by rwa [mul_assoc]⟩
    have := add (mono a (s := r * p) (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right height_zero_real (pow_le_one₀ (by norm_num) (by norm_num)))
        (by positivity))) h.1
    rwa [sub_add_sub_cancel] at this
  choose! f hf hf' using st
  let B : ℕ → Matrix κ κ S.Λ := fun n => Nat.rec 1 f n
  have hB : ∀ n, P n (B n) := fun n => by
    induction n with
    | zero => exact ⟨by simpa [B] using integrable_zero_2 (by positivity), fun g hg => by simpa [B] using b g hg⟩
    | succ n ih => exact hf n _ ih
  obtain ⟨L, t⟩ := ultralimit B (by norm_num : (1 / 2 : ℝ) < 1) fun n => hf' n _ (hB n)
  refine ⟨L, matrix_norm_bound_limit (t.sub_const 1) tendsto_const_nhds (.of_forall fun n => (hB n).1), fun g hg => sub_eq_zero.1 ?_⟩
  have t' := ((t_set_preserved_under_map (S.a g : S.Λ →+* S.Λ) (T.iso g) t).const_mul (S.up (ρ g))).sub t
  exact injectivity_outside_I fun ε e => mono (matrix_norm_bound_limit t' (to_transfer_data (by norm_num) (by norm_num)) (.of_forall fun n => (hB n).2 g hg)) e.le
end almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.X
