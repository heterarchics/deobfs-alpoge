import Proofs.diophantine_fraction_bounds
import Proofs.homogeneous_ideal_approximation
import Proofs.ackermann_function_growth
import Proofs.bounded_equivalence_classes

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.diophantine_homogeneous_fraction_bounds
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic fast_growing_bounds_algebraic.K MvPolynomial Matrix almost_complex_lattice_automorphic.smoothness_elimination_density.K almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P
open matrix_entrywise_analytic_complex_structure_analytic_matrices (fiber_set_bounded_dependence_structure integer_cast_bound_at_level)
open matrix_determinant_diophantine_approximation (poly_degree_bound_structure filtration_pair)
open matrix_determinant_diophantine_approximation.strong_group_action_data (equivariant_function_characterization_filtered_ring_approximation gamma_in_level3_implies_L_property mat2_mul_apply twist_trivial_for_group_element)
theorem feasible_set_def {G Q : Type} [Group G] [MulAction G Q] [Finite Q] {S : Set G} (q₀ : Q) (tr : ∀ q, ∃ g ∈ Subgroup.closure S, g • q₀ = q)
    {P : ℕ → G → Prop} (p0 : ∀ n, P n 1) (p1 : ∀ n g s, P n g → s = 1 ∨ s ∈ S ∨ s⁻¹ ∈ S → P (n + 1) (s * g)) (q : Q) :
    ∃ g, P (Nat.card Q) g ∧ g • q₀ = q := by
  let A := fun n => {q | ∃ g, P n g ∧ g • q₀ = q}
  have st : ∀ n s, s = 1 ∨ s ∈ S ∨ s⁻¹ ∈ S → ∀ q ∈ A n, s • q ∈ A (n + 1) := by
    rintro n s h _ ⟨g, a, rfl⟩
    exact ⟨_, p1 n g s a h, mul_smul _ _ _⟩
  have monomial_to_poly : ∀ n, A n ⊆ A (n + 1) := fun n q m => one_smul G q ▸ st n 1 (.inl rfl) q m
  have k : ∀ n, (∀ q, q ∈ A n) ∨ n ≤ (A n).ncard := fun n => by
    induction n with
    | zero => exact .inr (Nat.zero_le _)
    | succ n ih =>
      by_cases e : A (n + 1) ⊆ A n
      · refine .inl fun q => monomial_to_poly n ?_
        obtain ⟨g, m, rfl⟩ := tr q
        induction m using Subgroup.closure_induction_left with
        | one => exact ⟨1, p0 n, rfl⟩
        | mul_left x a y _ b => exact mul_smul x y q₀ ▸ e (st n x (.inr (.inl a)) _ b)
        | inv_mul_cancel x a y _ b => exact mul_smul x⁻¹ y q₀ ▸ e (st n x⁻¹ (.inr (.inr (by rwa [inv_inv]))) _ b)
      · exact ih.imp (fun a q => monomial_to_poly n (a q)) fun a => a.trans_lt (Set.ncard_lt_ncard ⟨monomial_to_poly n, e⟩)
  exact (k _).elim (· q) fun a => (Set.eq_of_subset_of_ncard_le (Set.subset_univ (A (Nat.card Q))) (by rwa [Set.ncard_univ])).ge (Set.mem_univ q)
theorem approx_mul_approximation_data_main {n a b : ℕ} {s g : gl_int n} (h : pure_shimura_bounds_composite_structure a s) (k : pure_shimura_bounds_composite_structure b g) : pure_shimura_bounds_composite_structure (n * a * b) (s * g) := by
  have e : ∀ {X Y : Matrix (Fin n) (Fin n) ℤ} {a b : ℕ}, (∀ i j, |X i j| ≤ a) → (∀ i j, |Y i j| ≤ b) → ∀ i j, |(X * Y) i j| ≤ n * (a * b) :=
    fun u v i j => by
      rw [mul_apply]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ => (abs_mul _ _).trans_le
        (mul_le_mul (u i l) (v l j) (abs_nonneg _) (Nat.cast_nonneg _))).trans_eq (by simp))
  refine fun i j => ⟨(e (fun i j => (h i j).1) (fun i j => (k i j).1) i j).trans_eq (by push_cast; ring), ?_⟩
  rw [_root_.mul_inv_rev]
  exact (e (fun i j => (k i j).2) (fun i j => (h i j).2) i j).trans_eq (by push_cast; ring)
section
variable {Q κ : Type} [Fintype Q] [Fintype κ] [DecidableEq κ] {v v' : Q → κ → ℂ}
def prod_pow_units (v : Q → κ → ℂ) (a : κ → Fin (Fintype.card Q + 1)) : ℂ := ∏ q, (fun i => ((a i : ℕ) : ℂ)) ⬝ᵥ v q
theorem wt_dot_g_diff {s : ℂ} (h : ∀ a, prod_pow_units v' a = s * prod_pow_units v a) (x : κ → ℂ) : ∏ q, x ⬝ᵥ v' q = s * ∏ q, x ⬝ᵥ v q := by
  have e : ∀ (v : Q → κ → ℂ) x, eval x (∏ q, matrix_determinant_diophantine_approximation.algebraic_dependence_evaluation.L (fun p => v p.1 p.2) q) = ∏ q, x ⬝ᵥ v q := fun v x => by
    simp only [map_prod, matrix_determinant_diophantine_approximation.algebraic_dependence_evaluation.eval_linear_form_eq_linear_form_eval, dotProduct_comm x]; rfl
  have d : ∀ v : Q → κ → ℂ, (∏ q, matrix_determinant_diophantine_approximation.algebraic_dependence_evaluation.L (fun p => v p.1 p.2) q).IsHomogeneous (Fintype.card Q) := fun v => by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun q _ => matrix_determinant_diophantine_approximation.algebraic_dependence_evaluation.linear_form_is_homogeneous_one_algebraic_dependence_evaluation (fun p => v p.1 p.2) q
  have := congrArg (eval x) (eq_zero_of_eval_zero_at_prod_finset _ (fun _ => (Finset.range (Fintype.card Q + 1)).image Nat.cast)
    (fun i => by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ i).trans ((d v').sub ((d v).C_mul s)).totalDegree_le)) fun x m => by
      choose a a1 a2 using fun i => Finset.mem_image.1 (m i)
      rw [map_sub, map_mul, eval_C, e, e, ← funext a2]
      exact sub_eq_zero.2 (h fun i => ⟨a i, Finset.mem_range.1 (a1 i)⟩))
  rwa [map_sub, map_mul, eval_C, e, e, map_zero, sub_eq_zero] at this
omit [DecidableEq κ] in
theorem hyp (H : Submodule ℂ (κ → ℂ)) (h : ∀ x ∈ H, ∏ q, x ⬝ᵥ v q = 0) : ∃ q, ∀ x ∈ H, v q ⬝ᵥ x = 0 := by
  classical
  by_contra! n
  refine Subspace.biUnion_ne_univ_of_top_notMem (s := Finset.univ.image fun q => (LinearMap.ker (dotProductBilin ℂ ℂ (v q))).comap H.subtype)
    (fun m => ?_) (Set.eq_univ_of_forall fun x => ?_)
  · obtain ⟨q, -, e⟩ := Finset.mem_image.1 m
    obtain ⟨x, a, b⟩ := n q
    exact b (e.ge (Submodule.mem_top (x := ⟨x, a⟩)))
  · obtain ⟨q, a, b⟩ := Finset.prod_eq_zero_iff.1 (h x x.2)
    exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_image_of_mem _ a)) ((dotProduct_comm _ _).trans b)
theorem character_nontrivial_implies_nonunit (h : ∀ q, v q ≠ 0) : prod_pow_units v ≠ 0 := by
  intro e
  obtain ⟨q, a⟩ := hyp (v := v) ⊤ fun x _ => (wt_dot_g_diff (v := v) (s := 0) (fun a => by rw [e, zero_mul]; rfl) x).trans (zero_mul _)
  exact h q (dotProduct_eq_zero _ fun x => a x trivial)
theorem proportional_component {s : ℂ} (h : ∀ a, prod_pow_units v' a = s * prod_pow_units v a) (s0 : s ≠ 0) (q' : Q) : ∃ q, ∃ c : ℂ, v q = c • v' q' := by
  obtain ⟨q, a⟩ := hyp (v := v) (LinearMap.ker (dotProductBilin ℂ ℂ (v' q'))) fun x m => (mul_eq_zero.1 ((wt_dot_g_diff h x).symm.trans
    (Finset.prod_eq_zero (Finset.mem_univ q') ((dotProduct_comm _ _).trans m)))).resolve_left s0
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (mem_span_of_iInf_ker_le_ker (L := fun _ : Unit => dotProductBilin ℂ ℂ (v' q'))
    (K := dotProductBilin ℂ ℂ (v q)) fun x m => a x ((Submodule.mem_iInf _).1 m ()))
  exact ⟨q, c (), dotProduct_eq _ _ fun x => by simpa using (LinearMap.congr_fun e x).symm⟩
variable (Q κ) in
theorem product_norm_lower_bound_diophantine_homogeneous_fraction_bounds : ∃ c : ℝ, 0 < c ∧ ∀ v : Q → κ → ℂ, (∀ q, v q ≠ 0) → c * ∏ q, ‖v q‖ ≤ ‖prod_pow_units v‖ := by
  obtain ⟨c, c0, h⟩ := (isCompact_univ_pi fun _ : Q => isCompact_sphere (0 : κ → ℂ) 1).exists_forall_le' (f := fun v => ‖prod_pow_units v‖)
    (Continuous.norm (f := prod_pow_units) (by unfold prod_pow_units; fun_prop)).continuousOn fun v m => norm_pos_iff.2 (character_nontrivial_implies_nonunit fun q e => by simpa [e] using m q trivial)
  refine ⟨c, c0, fun v n => ?_⟩
  have := h (fun q => ((‖v q‖ : ℂ))⁻¹ • v q) fun q _ => by simp [norm_smul, n q]
  rw [show prod_pow_units (fun q => ((‖v q‖ : ℂ))⁻¹ • v q) = (∏ q, (‖v q‖ : ℂ))⁻¹ • prod_pow_units v from funext fun a => by
    simp [prod_pow_units, Finset.prod_mul_distrib], norm_smul, norm_inv, norm_prod, ← div_eq_inv_mul,
    le_div_iff₀ (Finset.prod_pos fun q _ => by simp [n q])] at this
  simpa using this
theorem bounded_approximation_step {R : ℕ} (b : growth_param_conditions R) (l : Fintype.card Q ≤ R) (l' : Fintype.card κ ≤ R) (h : coordinate_integrality ℂ R v) (a) : vanishing_ideal_cone_geometry (A 9 R) (prod_pow_units v a) := by
  have : sc_reaches_class (sc_from_ack_two b) (Fintype.card Q) 0 := ⟨l⟩
  have : sc_reaches_class (sc_from_ack_two b) (Fintype.card κ) 0 := ⟨l'⟩
  have : ∀ i, sc_reaches_class (sc_from_ack_two b) (a i) 0 := fun i => ⟨(Nat.lt_succ_iff.1 (a i).2).trans l⟩
  have : algebraic_element ℂ (sc_from_ack_two b) v 0 := ⟨h⟩
  exact K.cons_bit (K := ℂ) (sc_from_ack_two b) 9 (b := ∏ q, ∑ i, ((a i : ℕ) : ℂ) * v q i) (by decide) ()
end

def bounded_entry_prop : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M Z (γ : gl_int D.n) y, growth_param_conditions Z → D.n ≤ Z → γ ∈ D.tag_of M → (∀ i j, |γ.1 i j| ≤ Z) → main_structure_valuation_subgroup_factorization D Z y → main_structure_valuation_subgroup_factorization D (A 1 Z) (multiplicative_action_instance γ y)
variable {D : data_bundle_almost_complex_lattice_automorphic} {F : ℕ → ℕ} {Γ : Subgroup (gl_int D.n)} {M B k r : ℕ} {u : vec_2 D.n ℝ → Fin r → ℂ}
theorem finite_transversal (L : Γ.relIndex (D.tag_of M) ≠ 0) (l : Γ.relIndex (D.tag_of M) ≤ k) (g : bounded_group_generation D M B) (q : D.tag_of M ⧸ Γ.subgroupOf (D.tag_of M)) :
    ∃ γ : D.tag_of M, pure_shimura_bounds_composite_structure ((D.n * (B + 1) + 1) ^ k) γ.1 ∧ (γ : D.tag_of M ⧸ Γ.subgroupOf (D.tag_of M)) = q := by
  have := Subgroup.fintypeOfIndexNeZero L
  have o : ∀ a, 0 < a → pure_shimura_bounds_composite_structure a (1 : gl_int D.n) := fun a p i j => by
    simp only [inv_one, Units.val_one, one_apply, and_self]
    split_ifs <;> simp [Nat.one_le_cast.2 p]
  obtain ⟨γ, a, b⟩ := feasible_set_def (G := D.tag_of M) (S := {γ | pure_shimura_bounds_composite_structure B γ.1}) (P := fun n γ => pure_shimura_bounds_composite_structure ((D.n * (B + 1) + 1) ^ n) γ.1) (↑(1 : D.tag_of M))
    (fun q => ⟨q.out, by
      rw [← Subgroup.mem_map_iff_mem (D.tag_of M).subtype_injective, MonoidHom.map_closure]
      exact Subgroup.closure_mono (fun γ m => by exact ⟨⟨γ, m.1⟩, m.2, rfl⟩) (g.1 q.out.2), by simp⟩) (fun n => o _ (by positivity))
    (fun n γ s a h => compatibility_condition_le_mono (approx_mul_approximation_data_main (a := B + 1) (by
      rcases h with rfl | h | h
      exacts [o _ B.succ_pos, compatibility_condition_le_mono h B.le_succ, compatibility_condition_le_mono (fun i j => (h i j).symm) B.le_succ]) a)
        (by rw [pow_succ']; exact Nat.mul_le_mul_right _ (Nat.le_succ _))) q
  exact ⟨γ, compatibility_condition_le_mono a (Nat.pow_le_pow_right (Nat.succ_pos _) l), by simpa using b⟩
theorem conditional_mid (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (h_algebra_closure_prop : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) (good_dim : bounded_ratio_property) (algebraicity_transfer : bounded_entry_prop) (g : fast_growing_structure F) (sd : bounded_integral_element_bounded_integrality D B) (v : OpSubgroupStructure M B) (ge : bounded_group_generation D M (F B)) (l : Γ ≤ D.tag_of M)
    (S : approximation_data_approximation_hypotheses_valuation_definitions_2 F D B Γ k u) : ∃ (w r : ℕ) (z : _ → Fin r → ℂ), diophantine_approximation_data_diophantine_homogeneous_fraction_bounds D M w z ∧ w ≤ F^[4] B ∧ r ≤ F^[4] B ∧ Val F^[9] D B z := by
  obtain ⟨⟨L, sz, va⟩, ⟨theta_specialization, teichmuller_eval⟩, g2⟩ := S
  obtain ⟨u0, extract_witness_from_existential_bounded_field_degree_framework⟩ := good_dim D k _ u teichmuller_eval
  have approximation_condition_torus_fourier_theta_series := descent_approximation_framework.filtered_ring_approximation.compatible_structure_canonical_family (D := D) v.1 v.2.1
  have i0 := mt (Subgroup.relIndex_eq_zero_of_le_right (H := Γ) approximation_condition_torus_fourier_theta_series.1) L.2.1.ne'
  have i_two_ge_one := (Subgroup.relIndex_le_of_le_right approximation_condition_torus_fourier_theta_series.1 L.2.1.ne').trans L.2.2
  have _ := Subgroup.fintypeOfIndexNeZero i0
  choose ρ r1 r2 using finite_transversal i0 i_two_ge_one ge
  replace i_two_ge_one := Nat.card_eq_fintype_card.ge.trans i_two_ge_one
  have property_N := fun γ : D.tag_of M => gamma_in_level3_implies_L_property (approximation_condition_torus_fourier_theta_series.1 γ.2)
  have J := fun (γ : D.tag_of M) y m n => pow_ne_zero n (vector_x cn (property_N γ) (y := y) m).1
  obtain ⟨V, hV⟩ : ∃ V : _ → _ → Fin r → ℂ, V = fun y q i => fiber_set_bounded_dependence_structure D ((ρ q)⁻¹ : D.tag_of M) k (u · i) y := ⟨_, rfl⟩
  have eval_subst_valuation : ∀ y q, V y q = (D.twisted_determinant (integer_cast_bound_at_level D ((ρ q)⁻¹ : D.tag_of M)) y ^ k)⁻¹ • u (multiplicative_action_instance ((ρ q)⁻¹ : D.tag_of M) y) := fun y q =>
    hV ▸ funext fun i => div_eq_inv_mul _ _
  have kernel_vanishes_on_range_complement : ∀ y ∈ D.X, ∀ q, V y q ≠ 0 := fun y m q => eval_subst_valuation y q ▸ smul_ne_zero (inv_ne_zero (J _ y m k)) (u0 _ (group_action_preserves_subset (property_N _) m))
  have gl_lift_valuation_cover : ∀ γ : D.tag_of M, ∀ y ∈ D.X, ∀ q, V (multiplicative_action_instance γ y) q = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k • V y (γ⁻¹ • q) := fun γ y m q => funext fun i => by
    have h : (ρ (γ⁻¹ • q))⁻¹ * (γ⁻¹ * ρ q) ∈ Γ.subgroupOf (D.tag_of M) := QuotientGroup.eq.1 (by
      rw [r2, ← smul_eq_mul, ← MulAction.Quotient.smul_coe, r2])
    have := (twist_trivial_for_group_element cn L.1 (theta_specialization i) h (group_action_preserves_subset (property_N ((ρ q)⁻¹ * γ)) m)).symm.trans (mat2_mul_apply cn _ (approximation_condition_torus_fourier_theta_series.1 ((ρ q)⁻¹ * γ).2) m)
    rw [hV]
    refine (mat2_mul_apply cn _ (approximation_condition_torus_fourier_theta_series.1 γ.2) m).trans (congrArg _ ((div_eq_iff (J ((ρ q)⁻¹ * γ) y m k)).2 (this.trans ((mul_comm _ _).trans ?_))))
    congr 2
    simp [mul_assoc]
  let e := (Fintype.equivFin (Fin r → Fin (Fintype.card (D.tag_of M ⧸ Γ.subgroupOf (D.tag_of M)) + 1))).symm
  have z0 : ∀ y ∈ D.X, prod_pow_units (V y) ∘ e ≠ 0 := fun y m a => character_nontrivial_implies_nonunit (kernel_vanishes_on_range_complement y m) (funext (e.surjective.forall.2 (congrFun a)))
  have : sc_reaches_class (sc_from_growth g sd.1) k 1 := ⟨le_of_add_le_left sz⟩
  have : sc_reaches_class (sc_from_growth g sd.1) r 1 := ⟨le_of_add_le_right sz⟩
  have : sc_reaches_class (sc_from_growth g sd.1) _ 1 := ⟨i_two_ge_one⟩
  have : sc_reaches_class (sc_from_growth g sd.1) (F B) 1 := ⟨le_rfl⟩
  have : sc_reaches_class (sc_from_growth g sd.1) D.n 0 := ⟨sd.2.1.1⟩
  refine ⟨k * Fintype.card (D.tag_of M ⧸ Γ.subgroupOf (D.tag_of M)), _, fun y => prod_pow_units (V y) ∘ e, ⟨v.1, v.2.1, Nat.mul_pos teichmuller_eval.1 Fintype.card_pos,
    fun a => ⟨?_, fun γ m y x => ?_⟩, z0, fun j f hf => ?_,
    fun x m x' m' ⟨t, t0, p⟩ => ?_⟩, count_in_set (sc_from_growth g sd.1) _ 4, count_in_set (sc_from_growth g sd.1) _ 4, fun B' b y c => ?_⟩
  · exact membership_preserved_on_X ((symplectic_family_condition D).prod_mem (t := Finset.univ) fun q _ => (symplectic_family_condition D).sum_mem (t := Finset.univ) fun i _ => (symplectic_family_condition D).smul_mem
      (((h_algebra_closure_prop D).2.2 _ k _ (property_N (ρ q)⁻¹)).1 (equivariant_function_characterization_filtered_ring_approximation.1 (theta_specialization i)).1) ((e a i : ℕ) : ℂ)) fun y _ => by simp [prod_pow_units, hV, dotProduct]
  · simp only [Function.comp, prod_pow_units, gl_lift_valuation_cover ⟨γ, m⟩ y x, dotProduct_smul, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul]
    exact congrArg _ (Equiv.prod_comp (MulAction.toPerm (⟨γ, m⟩⁻¹ : D.tag_of M)) fun q => (fun i => ((e a i : ℕ) : ℂ)) ⬝ᵥ V y q)
  · obtain ⟨C, hC⟩ := extract_witness_from_existential_bounded_field_degree_framework _ _ _ f approximation_condition_torus_fourier_theta_series (equivariant_function_characterization_filtered_ring_approximation.2 (mul_assoc k _ j ▸ hf))
    obtain ⟨c, c0, hc⟩ := product_norm_lower_bound_diophantine_homogeneous_fraction_bounds (D.tag_of M ⧸ Γ.subgroupOf (D.tag_of M)) (Fin r)
    refine ⟨|C| / c ^ j, fun y m => ?_⟩
    obtain ⟨q, -, a⟩ := Finset.exists_min_image Finset.univ (fun q => ‖V y q‖) Finset.univ_nonempty
    have h1 := hC _ (group_action_preserves_subset (property_N (ρ q)⁻¹) m)
    rw [show f _ = D.twisted_determinant (integer_cast_bound_at_level D _) y ^ _ * f y from hf.2 _ ((ρ q)⁻¹).2 y m, ← (eq_inv_smul_iff₀ (J _ y m k)).1 (eval_subst_valuation y q), norm_smul, mul_pow, norm_mul,
      ← norm_pow, ← pow_mul, mul_assoc k, mul_left_comm C] at h1
    rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow, e.surjective.pi_norm_comp]
    refine (le_of_mul_le_mul_left h1 (norm_pos_iff.2 (J _ y m _))).trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) (le_trans ?_ ((le_div_iff₀' c0).2 (hc _ (kernel_vanishes_on_range_complement y m)))) j
    exact (Finset.prod_const _).ge.trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) a)
  · obtain ⟨q, c, a⟩ := proportional_component (v := V x) (v' := V x') (e.surjective.forall.2 (congrFun p)) t0 default
    have c0 := left_ne_zero_of_smul (a.symm.trans_ne (kernel_vanishes_on_range_complement x m q))
    rw [eval_subst_valuation, eval_subst_valuation, smul_smul, ← inv_smul_eq_iff₀ (mul_ne_zero c0 (inv_ne_zero (J _ x' m' k))), smul_smul] at a
    obtain ⟨δ, d1, d2⟩ := g2 _ (group_action_preserves_subset (property_N (ρ q)⁻¹) m) _ (group_action_preserves_subset (property_N (ρ default)⁻¹) m')
      ⟨_, mul_ne_zero (inv_ne_zero (mul_ne_zero c0 (inv_ne_zero (J _ x' m' k)))) (inv_ne_zero (J _ x m k)), a.symm⟩
    refine ⟨_, mul_mem (ρ default).2 (mul_mem (l d1) ((ρ q)⁻¹).2), ?_⟩
    rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, ← d2, ← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2]
    simp [matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one]
  · have f_preserves_bound : ∀ j, B ≤ F^[j] B' := fun j => le_trans b (iterate_monotone_in_steps g j.zero_le B')
    have a1 : A 1 (F^[5] B') ≤ F^[6] B' := (ackermann_level_ordering (by omega) _).trans ((g.le _).trans (Function.iterate_succ_apply' F 5 B').ge)
    choose t t0 t1 using fun q => (va _ (f_preserves_bound 6) _ ((algebraicity_transfer D M _ _ y (le_trans sd.1 (f_preserves_bound 5)) (sd.2.1.1.trans (f_preserves_bound 5)) ((ρ q)⁻¹).2 (fun i j =>
      (compatibility_condition_le_mono (r1 q) ((count_in_set (sc_from_growth g sd.1) _ 5).trans (iterate_is_monotone g 5 b)) i j).2) (c.mono (iterate_monotone_in_steps g (Nat.zero_le 5) B'))).mono a1)).2
    refine ⟨z0 y c.1.1, ∏ q, t q * D.twisted_determinant (integer_cast_bound_at_level D ((ρ q)⁻¹ : D.tag_of M)) y ^ k, Finset.prod_ne_zero_iff.2 fun q _ =>
      mul_ne_zero (t0 q) (J _ y c.1.1 k), fun a => ?_⟩
    convert elem_pred_monotone (bounded_approximation_step (v := fun q => t q • u (multiplicative_action_instance ((ρ q)⁻¹ : D.tag_of M) y)) (le_trans sd.1 ((f_preserves_bound 6).trans (eval_le_constant_bound g _)))
      (i_two_ge_one.trans (g.mono (f_preserves_bound 6))) ((Fintype.card_fin r).le.trans ((le_of_add_le_right sz).trans (g.mono (f_preserves_bound 6)))) (fun p => t1 p.1 p.2.1) (e a))
      ((g.le _).trans ((Function.iterate_add_apply F 2 6 B').ge.trans (iterate_monotone_in_steps g (show 2 + 6 ≤ 9 by omega) B'))) using 1
    simp only [Function.comp, prod_pow_units, eval_subst_valuation, ← Finset.prod_mul_distrib, dotProduct_smul, smul_eq_mul]
    exact Finset.prod_congr rfl fun q _ => by rw [mul_assoc, mul_inv_cancel_left₀ (J _ y c.1.1 k)]

end fast_growing_bounds_algebraic.irreducible_triple_structure.diophantine_homogeneous_fraction_bounds
