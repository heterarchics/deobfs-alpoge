import Proofs.witt_poly_coefficient

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra)

section Helpers
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem truncate_congr_witt_vector_valuation_filtration_3 {R : Type} [CommRing R] {n : ℕ} {a b : WittVector p R}
    (h : ∀ j < n, a.coeff j = b.coeff j) :
    WittVector.truncate n a = WittVector.truncate n b := by
  ext i
  simp only [WittVector.coeff_truncate]
  exact h i i.2

omit [Fact p.Prime] in
private theorem coeff_of_X {S ι : Type} [CommRing S] (l : ι) {j : ℕ} (hj : j < m + 1) :
    (teichm_ller_lift p (fun _ : ι => m + 1) S l).coeff j = X (⟨(l, j), hj⟩ : tree_node_tree_pullback_submodule fun _ : ι => m + 1) := by
  simp only [teichm_ller_lift, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
private theorem ev_C {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : valuation_ring_structure p ι S) (c : K) : ev K dep z (C c) = algebraMap K S c := by
  simp [ev]

private theorem alg_hom_preserves_shifted_expression {K S S' ι κ : Type} [Field K] [CommRing S] [Algebra K S]
    [CommRing S'] [Algebra K S'] [Fintype κ]
    (F : (computable_with_exp_bound S fun _ : κ => m + 1) →ₐ[K] computable_with_exp_bound S' fun _ : κ => m + 1) (f : S → S')
    (hC : ∀ s, F (C s) = C (f s)) (hX : ∀ v, F (X v) = X v)
    {x : valuation_ring_structure p ι S} {ν : Matrix ι κ (WittVector p S)} {x' : valuation_ring_structure p ι S'}
    {ν' : Matrix ι κ (WittVector p S')}
    (hx : ∀ l, ∀ j < m + 1, f ((x l).coeff j) = (x' l).coeff j)
    (hν : ∀ l k, ∀ j < m + 1, f ((ν l k).coeff j) = (ν' l k).coeff j) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) :
    F (edge_point p m x ν Q) = edge_point p m x' ν' Q := by
  unfold edge_point
  rw [ev_map_commute]
  refine DFunLike.congr_fun (eval_congr_on_vars fun l => ?_) Q
  simp only [valuation_ring_structure.map, map_add, map_sum, map_mul]
  congr 1
  · exact truncate_congr_witt_vector_valuation_filtration_3 fun j hj => by simp [WittVector.map_coeff, hC, hx l j hj]
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    · exact truncate_congr_witt_vector_valuation_filtration_3 fun j hj => by simp [WittVector.map_coeff, hC, hν l k j hj]
    · exact truncate_congr_witt_vector_valuation_filtration_3 fun j hj => by rw [WittVector.map_coeff, coeff_of_X _ hj, coeff_of_X _ hj]; exact hX _

private theorem ring_hom_aeval_commute_algebraic_number_theory_minkowski {K S S' ι : Type} [Field K] [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (F : (computable_with_exp_bound S fun _ : ι => m + 1) →ₐ[K] computable_with_exp_bound S' fun _ : ι => m + 1) (f : S → S')
    (hC : ∀ s, F (C s) = C (f s)) (hX : ∀ v, F (X v) = X v) {x : valuation_ring_structure p ι S} {x' : valuation_ring_structure p ι S'}
    (hx : ∀ l, ∀ j < m + 1, f ((x l).coeff j) = (x' l).coeff j) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) :
    F (shift p m x Q) = shift p m x' Q := by
  unfold shift
  rw [ev_map_commute]
  refine DFunLike.congr_fun (eval_congr_on_vars fun l => ?_) Q
  simp only [valuation_ring_structure.map, Pi.add_apply, map_add]
  congr 1
  · exact truncate_congr_witt_vector_valuation_filtration_3 fun j hj => by simp [WittVector.map_coeff, hC, hx l j hj]
  · exact truncate_congr_witt_vector_valuation_filtration_3 fun j hj => by rw [WittVector.map_coeff, coeff_of_X _ hj, coeff_of_X _ hj]; exact hX _

private theorem shift_coeff_derivative {K S ι : Type} [Field K] [CommRing S] [Algebra K S] (x : valuation_ring_structure p ι S)
    (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) (I : spanning_communicator_condition fun _ : ι => m + 1) :
    (shift p m x Q).coeff I = ev K _ x (D p K I Q) := by
  have h := ring_hom_aeval_commute_algebraic_number_theory_minkowski (mapAlgHom (ev K (fun _ : ι => m + 1) x)) (ev K _ x)
    (fun s => by simp [mapAlgHom_apply]) (fun v => by simp [mapAlgHom_apply])
    (x := teichm_ller_lift p _ K) (x' := x) (fun l j hj => by rw [coeff_of_X _ hj]; exact ev_X_eq (K := K) x _) Q
  rw [← h, D_eq_coeff, mapAlgHom_apply, coeff_map]
  rfl

omit [Fact p.Prime] in
private theorem sum_equals_finsupp_weight_finsupp_weight_graded_submodule {ι : Type} [Fintype ι] [DecidableEq ι] (a : spanning_communicator_condition fun _ : ι => m + 1) :
    ∑ l, iterated_power_tower_bounded_height_finiteness p a l = Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => p ^ v.1.2) a := by
  simp only [iterated_power_tower_bounded_height_finiteness, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

private theorem finsupp_degree_eq_sum_monomial_lemmas {ι : Type} (a : spanning_communicator_condition fun _ : ι => m + 1) :
    degree_2 p (1 : ι → ℝ) a =
      (Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => p ^ v.1.2) a : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [degree_2, adjugate_times_eval, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

end Helpers

section matrix_data_bundle
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {ι κ : Type} [DecidableEq κ] (k : κ)

private def proj_finsupp_single_index (v : tree_node_tree_pullback_submodule fun _ : ι × κ => m + 1) : tree_node_tree_pullback_submodule fun _ : ι => m + 1 :=
  ⟨(v.1.1.1, v.1.2), v.2⟩

private def filter_k_part_mapped (b : spanning_communicator_condition fun _ : ι × κ => m + 1) : spanning_communicator_condition fun _ : ι => m + 1 :=
  Finsupp.mapDomain proj_finsupp_single_index (b.filter fun v => v.1.1.2 = k)

private def filter_not_k_part (b : spanning_communicator_condition fun _ : ι × κ => m + 1) : spanning_communicator_condition fun _ : ι × κ => m + 1 :=
  b.filter fun v => ¬ v.1.1.2 = k

omit [Fact p.Prime] in
private theorem weight_splits_by_kappa (w : ℕ → ℕ) (b : spanning_communicator_condition fun _ : ι × κ => m + 1) :
    Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => w v.1.2) (filter_k_part_mapped k b) +
      Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι × κ => m + 1 => w v.1.2) (filter_not_k_part k b) =
    Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι × κ => m + 1 => w v.1.2) b := by
  have h1 : Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => w v.1.2) (filter_k_part_mapped k b) =
      Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι × κ => m + 1 => w v.1.2)
        (b.filter fun v => v.1.1.2 = k) := by
    simp only [filter_k_part_mapped, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
    rfl
  rw [h1, filter_not_k_part, ← map_add, Finsupp.filter_add_filter_not]

omit [Fact p.Prime] in
private theorem filter_k_part_single (v : tree_node_tree_pullback_submodule fun _ : ι × κ => m + 1) (n : ℕ) :
    filter_k_part_mapped k (Finsupp.single v n) =
      if v.1.1.2 = k then Finsupp.single (proj_finsupp_single_index v) n else 0 := by
  split_ifs with h
  · rw [filter_k_part_mapped, Finsupp.filter_single_of_pos
      (p := fun v : tree_node_tree_pullback_submodule fun _ : ι × κ => m + 1 => v.1.1.2 = k) h, Finsupp.mapDomain_single]
  · rw [filter_k_part_mapped, Finsupp.filter_single_of_neg
      (p := fun v : tree_node_tree_pullback_submodule fun _ : ι × κ => m + 1 => v.1.1.2 = k) h, Finsupp.mapDomain_zero]

omit [Fact p.Prime] in
private theorem filter_not_k_part_single (v : tree_node_tree_pullback_submodule fun _ : ι × κ => m + 1) (n : ℕ) :
    filter_not_k_part k (Finsupp.single v n) = if v.1.1.2 = k then 0 else Finsupp.single v n := by
  split_ifs with h
  · exact Finsupp.filter_single_of_neg
      (p := fun v : tree_node_tree_pullback_submodule fun _ : ι × κ => m + 1 => ¬ v.1.1.2 = k) (not_not.2 h)
  · exact Finsupp.filter_single_of_pos
      (p := fun v : tree_node_tree_pullback_submodule fun _ : ι × κ => m + 1 => ¬ v.1.1.2 = k) h

omit [Fact p.Prime] in
private theorem filter_k_part_additive (b b' : spanning_communicator_condition fun _ : ι × κ => m + 1) :
    filter_k_part_mapped k (b + b') = filter_k_part_mapped k b + filter_k_part_mapped k b' := by
  rw [filter_k_part_mapped, filter_k_part_mapped, filter_k_part_mapped, Finsupp.filter_add, Finsupp.mapDomain_add]

omit [Fact p.Prime] in
private theorem filter_not_k_part_additive (b b' : spanning_communicator_condition fun _ : ι × κ => m + 1) :
    filter_not_k_part k (b + b') = filter_not_k_part k b + filter_not_k_part k b' :=
  Finsupp.filter_add

private theorem ev_monomial {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (z : valuation_ring_structure p (ι × κ) (computable_with_exp_bound (computable_with_exp_bound S fun _ : ι × κ => m + 1) fun _ : ι => m + 1))
    (hz : ∀ v : tree_node_tree_pullback_submodule fun _ : ι × κ => m + 1, (z v.1.1).coeff v.1.2 =
      if v.1.1.2 = k then X (proj_finsupp_single_index v) else C (X v))
    (b : spanning_communicator_condition fun _ : ι × κ => m + 1) (c : K) :
    ev K _ z (monomial b c) =
      monomial (filter_k_part_mapped k b) (monomial (filter_not_k_part k b) (algebraMap K S c)) := by
  have H_product_rule : b.prod (fun v n => ((z v.1.1).coeff v.1.2) ^ n) =
      monomial (filter_k_part_mapped k b) (monomial (filter_not_k_part k b) (1 : S)) := by
    induction b using Finsupp.induction with
    | zero =>
      simp only [Finsupp.prod_zero_index, filter_k_part_mapped, filter_not_k_part, Finsupp.filter_zero,
        Finsupp.mapDomain_zero, ← C_apply, map_one]
    | single_add v n b ratio_le_sum_cross hn ih =>
      rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
        Finsupp.prod_single_index (by simp), ih, hz, filter_k_part_additive, filter_not_k_part_additive,
        filter_k_part_single, filter_not_k_part_single]
      by_cases h : v.1.1.2 = k
      · simp only [h, ↓reduceIte]
        rw [X_pow_eq_monomial, monomial_mul_monomial, zero_add,
          one_mul]
      · simp only [h, ↓reduceIte]
        rw [← C_pow, X_pow_eq_monomial, C_mul_monomial,
          monomial_mul_monomial, zero_add, one_mul]
  simp only [ev, aeval_monomial]
  rw [H_product_rule, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, C_mul_monomial,
    C_mul_monomial, mul_one]

end matrix_data_bundle

section norm_axiomatization_property
variable {S σ τ α β : Type} [CommRing S]

omit [CommRing S] in
private theorem mem_submodule_iff_coeff {K : Type} [Field K] [CommRing S] [Algebra K S] {𝔅 : Submodule K S}
    {f : MvPolynomial σ S} : f ∈ mv_poly_coeff_submodule 𝔅 ↔ ∀ b, f.coeff b ∈ 𝔅 :=
  Iff.rfl

private theorem coeff_nonzero_of_sum_monomials (T : Finset α) (U : α → Finset β)
    (g : α → β → σ →₀ ℕ) (h : α → β → τ →₀ ℕ) (r : α → β → S) {a : σ →₀ ℕ} {b : τ →₀ ℕ}
    (kernel_nonzero : ((∑ i ∈ T, ∑ j ∈ U i, monomial (g i j) (monomial (h i j) (r i j)) :
      MvPolynomial σ (MvPolynomial τ S)).coeff a).coeff b ≠ 0) :
    ∃ i ∈ T, ∃ j ∈ U i, g i j = a ∧ h i j = b ∧ r i j ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply kernel_nonzero
  simp only [coeff_sum]
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
  classical
  rw [coeff_monomial]
  split_ifs with h1
  · rw [coeff_monomial]
    split_ifs with h2
    · exact hc i hi j hj h1 h2
    · rfl
  · simp

private theorem coeff_notin_submodule_of_sum {K : Type} [Field K] [Algebra K S]
    (𝔅 : Submodule K S) (T : Finset α) (U : α → Finset β) (g : α → β → σ →₀ ℕ)
    (h : α → β → τ →₀ ℕ) (r : α → β → S) {a : σ →₀ ℕ}
    (hn : (∑ i ∈ T, ∑ j ∈ U i, monomial (g i j) (monomial (h i j) (r i j)) :
      MvPolynomial σ (MvPolynomial τ S)).coeff a ∉ mv_poly_coeff_submodule 𝔅) :
    ∃ i ∈ T, ∃ j ∈ U i, g i j = a ∧ r i j ∉ 𝔅 := by
  by_contra hc
  push_neg at hc
  apply hn
  rw [coeff_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [coeff_sum]
  refine Submodule.sum_mem _ fun j hj => ?_
  rw [mem_submodule_iff_coeff]
  intro b
  classical
  rw [coeff_monomial]
  split_ifs with h1
  · rw [coeff_monomial]
    split_ifs with h2
    · exact hc i hi j hj h1
    · exact 𝔅.zero_mem
  · simpa using 𝔅.zero_mem

end norm_axiomatization_property

section good_hypothesis
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem shift_coeff_weight_bound_witt_vector_valuation_filtration_3 {K S ι : Type} [Field K] [CommRing S] [Algebra K S]
    [Fintype ι] {d : ℕ} {Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 d) (x : valuation_ring_structure p ι S)
    {I : spanning_communicator_condition fun _ : ι => m + 1} (h : (shift p m x Q).coeff I ≠ 0) :
    Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => p ^ v.1.2) I ≤ d * p ^ m := by
  classical
  rw [shift_coeff_derivative] at h
  have hD : D p K I Q ≠ 0 := fun h0 => h (by rw [h0, map_zero])
  obtain ⟨a, ha⟩ := ne_zero_iff.1 hD
  obtain ⟨b, hb, h_const_apply⟩ := hasse_derivative_support_weight_bound (mem_support_iff.2 ha)
  have total_coeff_degree := mem_closed_sublevel_iff.1 hQ b hb
  have hp : (0 : ℝ) < (p : ℝ) ^ m := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  rw [finsupp_degree_eq_sum_monomial_lemmas, div_le_iff₀ hp] at total_coeff_degree
  have h1 : Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => p ^ v.1.2) I ≤
      Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => p ^ v.1.2) b := by
    rw [← sum_equals_finsupp_weight_finsupp_weight_graded_submodule, ← sum_equals_finsupp_weight_finsupp_weight_graded_submodule, h_const_apply]
    exact Finset.sum_le_sum fun l _ => by rw [Pi.add_apply]; exact Nat.le_add_left _ _
  have h2 : Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => p ^ v.1.2) b ≤ d * p ^ m := by
    exact_mod_cast total_coeff_degree
  exact h1.trans h2

variable {K S ι κ : Type} [Field K] [CommRing S] [Algebra K S] [Fintype κ] [DecidableEq κ]

private theorem ghost_component_coeff_witt_vector_valuation_filtration_3 {R : Type} [CommRing R] (k : κ)
    (ν : Matrix ι κ (WittVector p R)) (l : ι) {j : ℕ} (hj : j < m + 1) :
    (witt_matrix_column_update p m 0 k ν l k).coeff j = X (⟨(l, j), hj⟩ : tree_node_tree_pullback_submodule fun _ : ι => m + 1) := by
  simp only [witt_matrix_column_update, ↓reduceIte, Pi.zero_apply, Nat.cast_zero, zero_add]
  exact coeff_of_X l hj

private theorem coeff_witt_poly_via_ghost (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) (x : valuation_ring_structure p ι S) (I : spanning_communicator_condition fun _ : κ => m + 1)
    (k : κ) (ν : Matrix ι κ (WittVector p S)) :
    (edge_point p m x ν Q).coeff I = ev S _ (fun l => ν l k)
      (((edge_point p m (valuation_ring_structure.map C (valuation_ring_structure.map C x)) (witt_matrix_column_update p m 0 k (witt_matrix_generic p m S ι κ))
        Q).coeff I).map (ev S _ fun q : ι × κ => ν q.1 q.2).toRingHom) := by
  set φ := ev S (fun _ : ι × κ => m + 1) (fun q : ι × κ => ν q.1 q.2) with hφ
  set ψ := ev S (fun _ : ι => m + 1) (fun l => ν l k) with hψ
  set ν₁ : Matrix ι κ (WittVector p (computable_with_exp_bound S fun _ : ι => m + 1)) :=
    fun l k' => if k' = k then teichm_ller_lift p _ S l else WittVector.map C (ν l k') with hν₁
  have hx1 : ∀ l, ∀ j < m + 1, mapAlgHom (φ.restrictScalars K)
      ((valuation_ring_structure.map (C : (computable_with_exp_bound S fun _ : ι × κ => m + 1) →+*
          computable_with_exp_bound (computable_with_exp_bound S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)
        (valuation_ring_structure.map (C : S →+* computable_with_exp_bound S fun _ : ι × κ => m + 1) x) l).coeff j) =
      (valuation_ring_structure.map (C : S →+* computable_with_exp_bound S fun _ : ι => m + 1) x l).coeff j := by
    intro l j hj
    simp [valuation_ring_structure.map, WittVector.map_coeff, mapAlgHom_apply, hφ, ev_C]
  have h_one_le_nu : ∀ l k', ∀ j < m + 1, mapAlgHom (φ.restrictScalars K)
      ((witt_matrix_column_update p m 0 k (witt_matrix_generic p m S ι κ) l k').coeff j) = (ν₁ l k').coeff j := by
    intro l k' j hj
    by_cases h : k' = k
    · subst h
      have e : ν₁ l k' = teichm_ller_lift p _ S l := by simp [hν₁]
      rw [ghost_component_coeff_witt_vector_valuation_filtration_3 _ _ l hj, e, coeff_of_X _ hj]
      exact MvPolynomial.map_X _ _
    · simp only [witt_matrix_column_update, witt_matrix_generic, hν₁, h, ↓reduceIte, WittVector.map_coeff,
        coeff_of_X _ hj]
      refine (MvPolynomial.map_C _ _).trans (congrArg C ?_)
      exact ev_X_eq (K := S) (fun q : ι × κ => ν q.1 q.2) _
  have h1 := alg_hom_preserves_shifted_expression (mapAlgHom (mapAlgHom (φ.restrictScalars K)))
    (mapAlgHom (φ.restrictScalars K)) (fun s => by simp [mapAlgHom_apply])
    (fun v => by simp [mapAlgHom_apply]) hx1 h_one_le_nu Q
  have hx2 : ∀ l, ∀ j < m + 1, (ψ.restrictScalars K) ((valuation_ring_structure.map C x l).coeff j) = (x l).coeff j := by
    intro l j hj
    simp [valuation_ring_structure.map, WittVector.map_coeff, hψ, ev_C]
  have h_nu_bound_3 : ∀ l k', ∀ j < m + 1, (ψ.restrictScalars K) ((ν₁ l k').coeff j) = (ν l k').coeff j := by
    intro l k' j hj
    by_cases h : k' = k
    · subst h
      simp only [hν₁, ↓reduceIte, coeff_of_X _ hj, AlgHom.coe_restrictScalars', hψ]
      exact ev_X_eq (K := S) (fun l => ν l k') _
    · simp [hν₁, h, WittVector.map_coeff, hψ, ev_C]
  have h2 := alg_hom_preserves_shifted_expression (mapAlgHom (ψ.restrictScalars K)) (ψ.restrictScalars K)
    (fun s => by simp [mapAlgHom_apply]) (fun v => by simp [mapAlgHom_apply]) hx2 h_nu_bound_3 Q
  have e1 : ((edge_point p m (valuation_ring_structure.map C (valuation_ring_structure.map C x)) (witt_matrix_column_update p m 0 k (witt_matrix_generic p m S ι κ))
      Q).coeff I).map φ.toRingHom = (edge_point p m (valuation_ring_structure.map C x) ν₁ Q).coeff I := by
    rw [← h1, mapAlgHom_apply, coeff_map]
    rfl
  have e2 : ψ ((edge_point p m (valuation_ring_structure.map C x) ν₁ Q).coeff I) = (edge_point p m x ν Q).coeff I := by
    rw [← h2, mapAlgHom_apply, coeff_map]
    rfl
  rw [e1, e2]

end good_hypothesis

section Top
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private theorem weight_preserved_under_sum_over_kappa {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {b : spanning_communicator_condition fun _ : ι × κ => m + 1} {I' : spanning_communicator_condition fun _ : ι => m + 1}
    (h : ∀ i, ∑ k, iterated_power_tower_bounded_height_finiteness p b (i, k) = iterated_power_tower_bounded_height_finiteness p I' i) :
    Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι × κ => m + 1 => p ^ v.1.2) b =
      Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => p ^ v.1.2) I' := by
  rw [← sum_equals_finsupp_weight_finsupp_weight_graded_submodule, ← sum_equals_finsupp_weight_finsupp_weight_graded_submodule, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => h i

theorem main_construction_holds_witt_vector_valuation_filtration_3 : main_construction_statement_witt_vector_valuation_filtration_3_2 := by
  intro h_local_bound_2 p _ m Γ θ d K S ι κ _ _ _ _ _ _ _ Q x 𝔅 I k hΓ hQ h_last_component_16 hI
  classical
  set x' : valuation_ring_structure p ι (computable_with_exp_bound (computable_with_exp_bound S fun _ : ι × κ => m + 1) fun _ : ι => m + 1) :=
    valuation_ring_structure.map C (valuation_ring_structure.map C x) with hx'
  refine ⟨(edge_point p m x' (witt_matrix_column_update p m 0 k (witt_matrix_generic p m S ι κ)) Q).coeff I,
    fun ν => coeff_witt_poly_via_ghost Q x I k ν, fun b => ?_, ?_⟩
  · set f := ev (computable_with_exp_bound S fun _ : ι × κ => m + 1) (fun _ : ι => m + 1) (fun l =>
      ((b l : ℕ) : WittVector p (computable_with_exp_bound (computable_with_exp_bound S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)) +
        teichm_ller_lift p _ _ l) with hf
    have hx : ∀ l, ∀ j < m + 1, (f.restrictScalars K) ((x' l).coeff j) = (x' l).coeff j := by
      intro l j hj
      simp [hx', valuation_ring_structure.map, WittVector.map_coeff, hf, ev_C]
    have hν : ∀ l k', ∀ j < m + 1,
        (f.restrictScalars K) ((witt_matrix_column_update p m 0 k (witt_matrix_generic p m S ι κ) l k').coeff j) =
          (witt_matrix_column_update p m b k (witt_matrix_generic p m S ι κ) l k').coeff j := by
      intro l k' j hj
      by_cases h : k' = k
      · subst h
        rw [ghost_component_coeff_witt_vector_valuation_filtration_3 _ _ l hj, AlgHom.coe_restrictScalars', hf]
        refine (MvPolynomial.aeval_X _ _).trans ?_
        simp [witt_matrix_column_update]
      · simp [witt_matrix_column_update, h, WittVector.map_coeff, hf, ev_C]
    have h := alg_hom_preserves_shifted_expression (mapAlgHom (f.restrictScalars K)) (f.restrictScalars K)
      (fun s => by simp [mapAlgHom_apply]) (fun v => by simp [mapAlgHom_apply]) hx hν Q
    rw [← h, mapAlgHom_apply, coeff_map]
    rfl
  obtain ⟨M, hM, h_m_bound_2⟩ := h_local_bound_2 p m Γ K ι κ hΓ
  have hsum : (edge_point p m x' (witt_matrix_column_update p m 0 k (witt_matrix_generic p m S ι κ)) Q).coeff I =
      ∑ I' ∈ (shift p m x' Q).support, ∑ b ∈ (M I' I).support,
        monomial (filter_k_part_mapped k b) (monomial (filter_not_k_part k b)
          ((shift p m x Q).coeff I' * algebraMap K S ((M I' I).coeff b))) := by
    have h_approx_cond_2 : ∀ I', (shift p m x' Q).coeff I' = C (C ((shift p m x Q).coeff I')) := by
      intro I'
      have h := ring_hom_aeval_commute_algebraic_number_theory_minkowski (mapAlgHom (IsScalarTower.toAlgHom K S
          (computable_with_exp_bound (computable_with_exp_bound S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)))
        (IsScalarTower.toAlgHom K S _) (fun s => by simp [mapAlgHom_apply])
        (fun v => by simp [mapAlgHom_apply]) (x := x) (x' := x')
        (fun l j hj => by simp [hx', valuation_ring_structure.map, WittVector.map_coeff, MvPolynomial.algebraMap_apply]) Q
      rw [← h, mapAlgHom_apply, coeff_map]
      simp [MvPolynomial.algebraMap_apply]
    have hz : ∀ v : tree_node_tree_pullback_submodule fun _ : ι × κ => m + 1,
        ((fun q : ι × κ => witt_matrix_column_update p m 0 k (witt_matrix_generic p m S ι κ) q.1 q.2) v.1.1).coeff
          v.1.2 = if v.1.1.2 = k then X (proj_finsupp_single_index v) else C (X v) := by
      intro v
      by_cases h : v.1.1.2 = k
      · rw [if_pos h]
        dsimp only
        rw [h, ghost_component_coeff_witt_vector_valuation_filtration_3 _ _ _ v.2]
        rfl
      · rw [if_neg h]
        simp only [witt_matrix_column_update, h, ↓reduceIte, witt_matrix_generic, WittVector.map_coeff, coeff_of_X _ v.2]
        rfl
    rw [(h_m_bound_2 _ (witt_matrix_column_update p m 0 k (witt_matrix_generic p m S ι κ)) I).2 x' Q]
    refine Finset.sum_congr rfl fun I' _ => ?_
    rw [h_approx_cond_2 I']
    conv_lhs => rw [(M I' I).as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ev_monomial k _ hz b, C_mul_monomial, C_mul_monomial]
  refine ⟨fun γ hγ => ?_, fun γ β kernel_nonzero => ?_⟩
  · rw [hsum] at hγ
    obtain ⟨I', -, b, hb, rfl, hr⟩ := coeff_notin_submodule_of_sum 𝔅 _ _ _ _ _ hγ
    have hs : (shift p m x Q).coeff I' ∉ 𝔅 := fun h => hr (by
      rw [mul_comm, ← Algebra.smul_def]; exact 𝔅.smul_mem _ h)
    have hs0 : (shift p m x Q).coeff I' ≠ 0 := fun h => hs (h ▸ 𝔅.zero_mem)
    have hidx : θ * p ^ m ≤ index p m Γ I' := by
      by_contra hlt; exact hs (h_last_component_16 I' (not_le.1 hlt))
    obtain ⟨height_bound_bilinear, -, h_bilinear_bound_3⟩ := hM I' I b hb
    have h1 := weight_splits_by_kappa k (fun j => j * p ^ j) b
    have h2 := weight_splits_by_kappa k (fun j => p ^ j) b
    have h3 := weight_preserved_under_sum_over_kappa height_bound_bilinear
    have h4 := shift_coeff_weight_bound_witt_vector_valuation_filtration_3 hQ x hs0
    beta_reduce at h1 h2
    constructor
    · have : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
      omega
    · omega
  · rw [hsum] at kernel_nonzero
    obtain ⟨I', -, b, hb, rfl, rfl, hr⟩ := coeff_nonzero_of_sum_monomials _ _ _ _ _ kernel_nonzero
    have hs0 : (shift p m x Q).coeff I' ≠ 0 := left_ne_zero_of_mul hr
    obtain ⟨height_bound_bilinear, -, -⟩ := hM I' I b hb
    have h2 := weight_splits_by_kappa k (fun j => p ^ j) b
    have h3 := weight_preserved_under_sum_over_kappa height_bound_bilinear
    have h4 := shift_coeff_weight_bound_witt_vector_valuation_filtration_3 hQ x hs0
    beta_reduce at h2
    have hp : (0 : ℝ) < (p : ℝ) ^ m := by
      have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      positivity
    rw [finsupp_degree_eq_sum_monomial_lemmas, finsupp_degree_eq_sum_monomial_lemmas, ← add_div, div_le_iff₀ hp]
    exact_mod_cast (h2.trans h3).le.trans h4

end Top

end bounded_height_framework_2.witt_vector_valuation_filtration
