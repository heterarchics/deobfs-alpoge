module

public import Proofs.multifreq_digit_decomp

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sc_butterfly_convolution

open normed_smul_metric_space katet_metric_space

section Seq

variable {Γ : Type} [Fintype Γ]

def independent_sequence (E : ℕ → product_finite_type → Γ) : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ), uniform_random_variable fun ω α => E (i α) ω

variable {E : ℕ → product_finite_type → Γ} (hE : independent_sequence E)

include hE

theorem independent_sequence.shifted_pair {a b : ℕ} (h : a ≠ b) : uniform_random_variable (shifted_pair (E a) (E b)) := by
  have inj : Function.Injective ![a, b] := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  exact indep_equiv_map (hE (Fin 2) ⟨_, inj⟩) (piFinTwoEquiv fun _ => _)

theorem independent_sequence.exists_shifted_independent : ∃ g, independent_shift_structure (E 0) (fun i => E (i + 1)) g := by
  have conj : ∀ i : ℕ, ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g (E 0) = E 0 ∧ loc_action g (E 1) = E (i + 1) := fun i => by
    obtain ⟨g, hg⟩ := conj' (hE.shifted_pair one_ne_zero).1 (hE.shifted_pair i.succ_ne_zero).1 fun c =>
      ((hE.shifted_pair one_ne_zero).2 c).trans ((hE.shifted_pair i.succ_ne_zero).2 c).symm
    exact ⟨g, congrArg (Prod.snd ∘ ·) hg, congrArg (Prod.fst ∘ ·) hg⟩
  choose g hg using conj
  refine ⟨g, ⟨fun i => (hg i).1, fun i => (hg i).2, fun i => ?_⟩⟩
  refine (indep_of_finite_family (hE (Fin (i + 2)) Fin.valEmbedding) (Fin.last (i + 1))).mono (fun _ _ e => e)
    fun ω ω' e => Prod.ext ?_ (funext fun l => ?_)
  · exact congrFun e ⟨0, fun h => by simp [Fin.ext_iff] at h⟩
  · exact congrFun e ⟨l.succ.castSucc, fun h => by simp [Fin.ext_iff] at h; omega⟩

end Seq

section cone_truncation_and_extension

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

omit [AddCommGroup Γ] in
theorem independent_sequence.tendsto_cocycle_limit {E : ℕ → product_finite_type → Γ} (hE : independent_sequence E) {z : (product_finite_type → Γ) → (product_finite_type → Γ) → W.M.F}
    (hz : ∀ (g : equiv_relabeling_as_monodromy_matrix) L L', uniform_random_variable (probabilistic_independence_bounds.shifted_pair L L') → g • z L L' = z (loc_action g L) (loc_action g L')) :
    Tendsto (stab_preserved_under fun i => z (E 0) (E (i + 1))) atTop (𝓝 (preserves_truncation (E 0) (z (E 0) (E 1)))) := by
  have fx : ∀ {a b : ℕ}, a ≠ b → stabilizer_of_coloring (probabilistic_independence_bounds.shifted_pair (E a) (E b)) (z (E a) (E b)) :=
    fun {a b} hab g hg => by
      rw [hz g _ _ (hE.shifted_pair hab),
        show loc_action g (E a) = E a from funext fun ω => congrArg Prod.fst (congrFun hg ω),
        show loc_action g (E b) = E b from funext fun ω => congrArg Prod.snd (congrFun hg ω)]
  obtain ⟨g, hg⟩ := hE.exists_shifted_independent
  refine ((independent_shift_averaging_convergence hg (fx (a := 0) (b := 1) one_ne_zero.symm)).2).congr fun N => partial_sum_congruence_modular_pair_constructions fun i _ => ?_
  rw [hz (g i) _ _ (hE.shifted_pair (by decide : (0 : ℕ) ≠ 1)), hg.keep i, hg.move i]

def convolution_like_def (c : ℝ≥0) (y : (product_finite_type → Γ) → W.M.F) (L L' : product_finite_type → Γ) : W.M.F :=
  y L' ⊞₂ c • kernel_quotient_path_construction W fun ω => L ω + L' ω

theorem convolution_equivariance_multilinear_form_constructions_3 {y : (product_finite_type → Γ) → W.M.F} (hy : Eqv y) (c : ℝ≥0) (g : equiv_relabeling_as_monodromy_matrix) (L L' : product_finite_type → Γ)
    (h : uniform_random_variable (shifted_pair L L')) :
    g • convolution_like_def c y L L' = convolution_like_def c y (loc_action g L) (loc_action g L') := by
  rw [convolution_like_def, convolution_like_def, smul_add_distributive, hy g L' (indep_pair_iff_probabilistic_independence_bounds_3.1 h).2.1, smul_comm,
    W_equivariance g (show Loc fun ω => L ω + L' ω from h.1.comp fun p => p.1 + p.2)]
  rfl

theorem independent_sequence.tendsto_convolution_limit {E : ℕ → product_finite_type → Γ} (hE : independent_sequence E) {y : (product_finite_type → Γ) → W.M.F} (hy : Eqv y)
    (c : ℝ≥0) :
    Tendsto (stab_preserved_under fun i => convolution_like_def c y (E 0) (E (i + 1))) atTop (𝓝 (meet_ladder W c y (E 0))) := by
  convert hE.tendsto_cocycle_limit (z := convolution_like_def c y) fun g L L' h => convolution_equivariance_multilinear_form_constructions_3 hy c g L L' h using 2
  exact equiv_map_expansion hy c (hE.shifted_pair zero_ne_one)

end cone_truncation_and_extension

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

theorem frobenius_zero_at_zero : tensor_decomposition_constrained p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by
  simp [tensor_decomposition_constrained]

theorem zero_at_one : tensor_decomposition_constrained p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by
  have : Fact (1 < p ^ (n + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) (Fact.out : p.Prime).one_lt⟩
  simp [tensor_decomposition_constrained, ZMod.val_one]

def two_linear_forms_mf (D : dense_data_structure W) (c : ℝ≥0) (β : ℕ → ℝ → ℝ≥0) (L L' : product_finite_type → ZMod (p ^ n)) : W.M.F :=
  multifreq_from_digit_tuple D β (zmod_pn_digit_equiv p n ∘ L') ⊞₂ multifreq_from_digit_tuple D (fun _ _ => c) fun ω => zmod_pn_digit_equiv p n (L ω) + zmod_pn_digit_equiv p n (L' ω)

variable [W.IsDense] (D : dense_data_structure W) (c : ℝ≥0) {β : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, measurable_bdd_above_on_Ico p (β i))

omit [W.IsDense] in
theorem multivariate_to_univariate {L L' : product_finite_type → ZMod (p ^ n)} (h : uniform_random_variable (shifted_pair L L')) :
    uniform_random_variable (shifted_pair (zmod_pn_digit_equiv p n ∘ L) (zmod_pn_digit_equiv p n ∘ L')) := by
  exact h.comp (equiv_is_valid ((zmod_pn_digit_equiv p n).prodCongr (zmod_pn_digit_equiv p n)))

omit [W.IsDense] in
theorem distributive_function_composition (β : ℕ → ℝ → ℝ≥0) (L : product_finite_type → ZMod (p ^ n)) :
    multifreq_from_digit_tuple D β (zmod_pn_digit_equiv p n ∘ L) = digit_weighted_sum D n β L := by
  show digit_weighted_sum D n β ((zmod_pn_digit_equiv p n).symm ∘ zmod_pn_digit_equiv p n ∘ L) = _
  rw [← Function.comp_assoc, Equiv.symm_comp_self]
  rfl

omit [W.IsDense] in
theorem convolution_decomposition_multilinear_form_constructions (β : ℕ → ℝ → ℝ≥0) (L L' : product_finite_type → ZMod (p ^ n)) : two_linear_forms_mf D c β L L' =
    span_of_finset_pairwise (Finset.range n) (fun i => D.filter_set_def (β i) (tensor_decomposition_constrained p i ∘ L')) ⊞₂
      span_of_finset_pairwise (Finset.range n) fun i =>
        D.filter_set_def (fun _ => c) fun ω => tensor_decomposition_constrained p i (L ω) + tensor_decomposition_constrained p i (L' ω) := by
  have e : ∀ (x : ZMod (p ^ n)) (i : Fin n), zmod_pn_digit_equiv p n x i = tensor_decomposition_constrained p i x := fun x i => by
    simpa using (zmod_pn_digit_extract i.2 (zmod_pn_digit_equiv p n x)).symm
  rw [two_linear_forms_mf, multifreq_as_sum_of_integrals D (E := zmod_pn_digit_equiv p n ∘ L') (u := fun i => D.filter_set_def (β i) (tensor_decomposition_constrained p i ∘ L')) fun i =>
      congrArg _ (funext fun ω => e _ i),
    multifreq_as_sum_of_integrals D (u := fun i => D.filter_set_def (fun _ => c) fun ω => tensor_decomposition_constrained p i (L ω) + tensor_decomposition_constrained p i (L' ω))
      fun i => congrArg _ (funext fun ω => by simp [e])]

include hβ

theorem convolution_equivariance_multilinear_form_constructions_4 (g : equiv_relabeling_as_monodromy_matrix) (L L' : product_finite_type → ZMod (p ^ n)) (h : uniform_random_variable (shifted_pair L L')) :
    g • two_linear_forms_mf D c β L L' = two_linear_forms_mf D c β (loc_action g L) (loc_action g L') := by
  have u := multivariate_to_univariate h
  rw [two_linear_forms_mf, two_linear_forms_mf, smul_add_distributive]
  congr 1
  · exact (multifreq_is_valid D hβ).eqv g _ (pair_independent_snd u)
  · exact (multifreq_is_valid D fun _ => measurable_bdd_above_on_Ico.const c).eqv g _ (pair_independent_snd (pairwise_indep_sum u))

theorem convolution_reduction {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (h_kernel_cond : ∀ i μ, β i μ ≤ ϱ) {L L' : product_finite_type → ZMod (p ^ n)}
    (h : uniform_random_variable (shifted_pair L L')) : preserves_truncation L (two_linear_forms_mf D c β L L') = digit_weighted_sum D n ((fun _ _ => c) ⊓ β) L := by
  rw [barycenter_eq_of_equivalent (Z := L) (Z' := zmod_pn_digit_equiv p n ∘ L) (fun _ _ e => (zmod_pn_digit_equiv p n).injective e)
    (fun _ _ e => congrArg (zmod_pn_digit_equiv p n) e), ← distributive_function_composition]
  exact multifreq_truncation_identity D hβ (fun _ => measurable_bdd_above_on_Ico.const c) h0 h_kernel_cond (multivariate_to_univariate h)

theorem convolution_upper_bound_multilinear_form_constructions (hp : 3 ≤ p) {x : modular_function_space W (n + 1)} (hx : Eqv x)
    (Z_satisfies_relation : ∀ L, uniform_random_variable L → corner_distance_structure (weighted_sum_construction_probabilistic_independence_bounds W (n + 1) L) (x L) (digit_weighted_sum D (n + 1) β L))
    {L L' : product_finite_type → ZMod (p ^ (n + 1))} (h : uniform_random_variable (shifted_pair L L')) :
    corner_distance_structure (multilinear_form_from_evaluations W (n + 1) ![L, L']) (convolution_like_def c x L L') (two_linear_forms_mf D c β L L') := by
  have hL : uniform_random_variable fun ω => L ω + L' ω := pair_independent_snd (pairwise_indep_sum h)
  have one : ∀ _ : ℕ, measurable_bdd_above_on_Ico p 1 := fun _ => measurable_bdd_above_on_Ico.const 1
  have lift_upper_half_plane : digit_weighted_sum D (n + 1) (fun _ _ => c) (fun ω => L ω + L' ω) =
      c • kernel_quotient_path_construction W (fun ω => L ω + L' ω) := by
    rw [show (fun (_ : ℕ) (_ : ℝ) => c) = c • fun _ : ℕ => (1 : ℝ → ℝ≥0) by funext i μ; simp,
      (weight_family_linearity one one c hL).2.1, unit_weight_recovers_W hL]
  have implies_euclidean_plane : uniform_random_variable fun ω α => ![L, L'] α ω := by
    convert indep_equiv_map h (piFinTwoEquiv fun _ => _).symm using 1
    funext ω α; fin_cases α <;> rfl
  let g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (n + 1))) := !![1, 1; 0, 1]
  have hg : IsUnit g := by simp [g, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
  have relative_measure_of_cell_submodule : integral_step_def (g 0) ![L, L'] = fun ω => L ω + L' ω := by funext ω; simp [integral_step_def, g, Fin.sum_univ_two]
  have l1 : integral_step_def (g 1) ![L, L'] = L' := by funext ω; simp [integral_step_def, g, Fin.sum_univ_two]
  have ch := p_adic_lift_bound (D := D) implies_euclidean_plane g hg ![fun _ _ => c, β]
    (Fin.forall_fin_two.2 ⟨fun _ => measurable_bdd_above_on_Ico.const c, hβ⟩)
    ![c • kernel_quotient_path_construction W fun ω => L ω + L' ω, x L']
    (Fin.forall_fin_two.2
      ⟨by simp only [Matrix.cons_val_zero, relative_measure_of_cell_submodule]; exact (fixed_set_of_cocycle_nonempty_closed _).1.smul c _ (W_Z_satisfies_predicate hL.1),
        by simp only [Matrix.cons_val_one, l1]; exact hx.span_implies (pair_independent_snd h)⟩)
    (Fin.forall_fin_two.2 ⟨by simp only [Matrix.cons_val_zero, relative_measure_of_cell_submodule, lift_upper_half_plane]; simp [corner_distance_structure, shifted_distance_infimum],
      by simp only [Matrix.cons_val_one, l1]; exact Z_satisfies_relation L' (pair_independent_snd h)⟩) hp
  rw [finset_sum_split_two, finset_sum_split_two] at ch
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ch
  rw [convolution_like_def, convolution_decomposition_multilinear_form_constructions, op_commutativity (x L'), op_commutativity (span_of_finset_pairwise _ fun i => D.filter_set_def (β i) _)]
  convert ch using 3 <;> funext i <;> congr 1 <;> funext ω <;>
    simp [mod_p_linear_combination, integral_step_def, g, Fin.sum_univ_two, zero_at_one, frobenius_zero_at_zero]

omit [W.IsDense] in
theorem convolution_preserves_relation {Ξ h_dense_subspace : W.M.F} (top_relation : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair Ξ h_dense_subspace) {L L' : product_finite_type → ZMod (p ^ n)}
    (h : uniform_random_variable (shifted_pair L L'))
    (transitive_via : ∀ i < n, ∀ y, stabilizer_of_coloring (shifted_pair (tensor_decomposition_constrained p i ∘ L) (tensor_decomposition_constrained p i ∘ L')) y → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace y) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (two_linear_forms_mf D c β L L') := by
  have cone := (sublevel_set_is_closed_cone W.mass top_relation).cone
  have hd : ∀ i < n, uniform_random_variable (shifted_pair (tensor_decomposition_constrained p i ∘ L) (tensor_decomposition_constrained p i ∘ L')) := fun i hi =>
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨(indep_fst h).comp (digit_injective hi), (pair_independent_snd h).comp (digit_injective hi),
      (joint_valid_implies_independent h).mono (fun _ _ e => by simp [e]) fun _ _ e => by simp [e]⟩
  rw [convolution_decomposition_multilinear_form_constructions D c β L L']
  refine cone.box _ (convex_cone_with_addition.span_of_finset_pairwise cone fun i hi => ?_) _ (convex_cone_with_addition.span_of_finset_pairwise cone fun i hi => ?_) <;>
    rw [Finset.mem_range] at hi
  · exact transitive_via i hi _ (stabilizer_of_coloring.mono (Eqv.span_implies (D.eqv _ (hβ i))
      (pair_independent_snd (hd i hi)))
      fun _ _ e => congrArg Prod.snd e)
  · exact transitive_via i hi _ (stabilizer_of_coloring.mono (Eqv.span_implies (D.eqv _ (measurable_bdd_above_on_Ico.const c))
      (pair_independent_snd (pairwise_indep_sum (hd i hi))))
      fun _ _ e => congrArg (fun z : ZMod p × ZMod p => z.1 + z.2) e)

omit hβ in
include D in
theorem inner_product_independence {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → product_finite_type → ZMod (p ^ n)}
    (hE : uniform_random_variable fun ω α => E α ω)
    (a : σ) {x y : W.M.F} (hx : stabilizer_of_coloring (E a) x) (hy : stabilizer_of_coloring (E a) y) :
    shifted_distance_infimum (multilinear_form_from_evaluations W n E) x y = shifted_distance_infimum (weighted_sum_construction_probabilistic_independence_bounds W n (E a)) x y := by
  have hF : uniform_random_variable fun ω (k : σ × Fin n) => (tensor_decomposition_constrained p k.2 ∘ E k.1) ω :=
    hE.comp (equiv_is_valid ((Equiv.arrowCongr (Equiv.refl σ)
      (Equiv.ofBijective _ (digit_bijective n))).trans (Equiv.curry _ _ _).symm))
  obtain ⟨𝒦, flat, mem, apply_satisfies, -⟩ := D.flat hF
  have unit_interval_measure := (indep_pi_iff.1 hE).1
  have evaluated_family_in_kernel : ∀ α, weighted_sum_construction_probabilistic_independence_bounds W n (E α) ∈ 𝒦 := fun α => (convex_set_implies_midpoint_closed flat).span_of_finset_pairwise fun i hi => by
    have hi := Finset.mem_range.1 hi
    rw [← unit_weight_recovers_W (D := D) ((unit_interval_measure α).comp (reduction_injective_probabilistic_independence_bounds hi.le))]
    exact (convex_set_implies_midpoint_closed flat).span_of_finset_pairwise fun k hk => by
      have hk := Finset.mem_range.1 hk
      rw [show tensor_decomposition_constrained p k ∘ residual_map p i ∘ E α = tensor_decomposition_constrained p k ∘ E α from funext fun ω => digit_of_reduction hk hi.le _]
      exact mem _ (α, ⟨k, hk.trans hi⟩) (measurable_bdd_above_on_Ico.const 1)
  have fix : ∀ α, stabilizer_of_coloring (E α) (weighted_sum_construction_probabilistic_independence_bounds W n (E α)) := fun α => (weighted_sum_is_equidistributed n).span_implies (unit_interval_measure α)
  rw [multilinear_form_from_evaluations, ← Finset.insert_erase (Finset.mem_univ a),
    independent_sum_insert flat (Finset.notMem_erase a _) fun α _ => evaluated_family_in_kernel α]
  refine inner_product_indep_collapse (indep_of_finite_family hE a).symm (apply_satisfies _ ((convex_set_implies_midpoint_closed flat).span_of_finset_pairwise fun α _ => evaluated_family_in_kernel α)).1
    ((fixed_set_of_cocycle_nonempty_closed _).1.span_of_finset_pairwise fun β hβ =>
      (fix β).mono fun _ _ e => congrFun e ⟨β, Finset.ne_of_mem_erase hβ⟩) (fix a) hx hy

theorem zmod_shift_division (hp : 3 ≤ p) {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (h_kernel_cond : ∀ i μ, β i μ ≤ ϱ) {x : modular_function_space W (n + 1)}
    (hx : Eqv x)
    (Z_satisfies_relation : ∀ L, uniform_random_variable L → corner_distance_structure (weighted_sum_construction_probabilistic_independence_bounds W (n + 1) L) (x L) (digit_weighted_sum D (n + 1) β L))
    {E : ℕ → product_finite_type → ZMod (p ^ (n + 1))} (hE : independent_sequence E) :
    norm_from_origin (meet_ladder W c x (E 0)) ^ 2 +
      shifted_distance_infimum (weighted_sum_construction_probabilistic_independence_bounds W (n + 1) (E 0)) (meet_ladder W c x (E 0))
          (digit_weighted_sum D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 ≤
        norm_from_origin (digit_weighted_sum D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 := by
  have u0 : uniform_random_variable (E 0) := indep_fst (hE.shifted_pair zero_ne_one)
  have hy' := hE.tendsto_cocycle_limit (z := two_linear_forms_mf D c β) fun g L L' h => convolution_equivariance_multilinear_form_constructions_4 D c hβ g L L' h
  rw [convolution_reduction D c hβ h0 h_kernel_cond (hE.shifted_pair zero_ne_one)] at hy'
  refine limit_inequality_with_pairing (hE.tendsto_convolution_limit hx c) hy' fun N => ?_
  have hU := hE (Fin (N + 2)) Fin.valEmbedding
  obtain ⟨Z, -, ind⟩ := exists_independent_rename Unit hU.1
  obtain ⟨B, hB, -⟩ := hU.indep_implies_exists_basis ind.symm
  obtain ⟨h_dense_subspace, top_relation, -, -, -, transitive_via⟩ :=
    p_adic_function_decomposition (W := W) (n := n + 1) (E := fun α : Fin (N + 2) => E α) hU hB
  refine ⟨_, h_dense_subspace, top_relation, fun i hi => ⟨?_, ?_⟩, ?_⟩
  · exact convolution_preserves_relation D c hβ top_relation (hE.shifted_pair (by omega : 0 ≠ i + 1)) fun j hj y hy => transitive_via j hj y
      (hy.mono fun _ _ e => Prod.ext (congrFun e ⟨0, by omega⟩) (congrFun e ⟨i + 1, by omega⟩))
  · have hp2 := hE.shifted_pair (by omega : 0 ≠ i + 1)
    have galois_topology_filter := convolution_upper_bound_multilinear_form_constructions D c hβ hp hx Z_satisfies_relation hp2
    let emb : Fin 2 ↪ Fin (N + 2) := ⟨![⟨0, by omega⟩, ⟨i + 1, by omega⟩], by
      intro a b h; fin_cases a <;> fin_cases b <;> simp_all [Fin.ext_iff]⟩
    have fx : ∀ {z : _ → _ → W.M.F},
        (∀ g : equiv_relabeling_as_monodromy_matrix, g • z (E 0) (E (i + 1)) = z (loc_action g (E 0)) (loc_action g (E (i + 1)))) →
          stabilizer_of_coloring (fun ω β => E (emb β) ω) (z (E 0) (E (i + 1))) := fun hz g hg => by
      rw [hz g, show loc_action g (E 0) = E 0 from funext fun ω => congrFun (congrFun hg ω) 0,
        show loc_action g (E (i + 1)) = E (i + 1) from funext fun ω => congrFun (congrFun hg ω) 1]
    refine (embedding_invariance_w_function (E := fun α : Fin (N + 2) => E α) hU emb (fx fun g => convolution_equivariance_multilinear_form_constructions_3 hx c g _ _ hp2)
      (fx fun g => convolution_equivariance_multilinear_form_constructions_4 D c hβ g _ _ hp2)).2 ?_
    convert galois_topology_filter using 2
    funext β
    fin_cases β <;> rfl
  · exact (inner_product_independence D hU ⟨0, by omega⟩ ((transformed_map_is_equiv hx c).span_implies u0)
      ((weight_family_is_admissible fun i => (measurable_bdd_above_on_Ico.const c).min (hβ i).1).eqv.span_implies u0)).ge

end entropy_decomposition_determinant.probabilistic_independence_bounds.sc_butterfly_convolution
