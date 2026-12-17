module
public import Proofs.frobenius_map_truncation

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices.teichmuller_lift_norm_bounds
open MvPolynomial valuation_weight_filtration entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.height_bound_implications.bounded_pole_structure bounded_height_framework.height_bound_implications.subalgebra_extension_existence bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.height_bound_implications.rational_point_def (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms)
open bounded_height_framework.height_bound_implications.Core (matrix_system_scalar)
open Fintype (card)

section Section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def teichmuller_coefficient_map {σ S : Type} [DecidableEq σ] [CommRing S] {r' r : ℕ}
    (x : triplet_structure p (σ ⊕ Fin r) S) (ν : (σ ⊕ Fin r) × Fin r' → WittVector p S) :
    σ ⊕ Fin r → Fin r' ⊕ Fin r → S :=
  fun l => Sum.elim (fun a => (x l).coeff 0 * (ν (l, a)).coeff 0)
    fun k => if l = .inr k then (x (.inr k)).coeff 0 else 0

def teichmuller_lift_inl (K σ : Type) [Field K] (r' r : ℕ) :
    triplet_structure p (σ ⊕ Fin r) (main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) :=
  fun l => teichm_ller_lift p _ K (.inl l)

def teichmuller_lift_inr (K σ : Type) [Field K] (r' r : ℕ) :
    (σ ⊕ Fin r) × Fin r' → WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) :=
  fun la => teichm_ller_lift p _ K (.inr la)

def teichmuller_coefficient_extraction (K σ : Type) [Field K] [DecidableEq σ] (r' r w : ℕ) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (σ ⊕ Fin r))
    (I : spanning_communicator_condition fun _ : Fin r' ⊕ Fin r => m + 1) :
    main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1 :=
  (linear_combination_of_evaluations p m (teichmuller_coefficient_map (teichmuller_lift_inl (p := p) (m := m) K σ r' r) (teichmuller_lift_inr K σ r' r))
    (index_var p m w (shift p m (teichmuller_lift_inl K σ r' r) Q))).coeff I

lemma evaluation_matches_coefficient {K Ω σ : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq σ]
    {r' r : ℕ} (w : ℕ) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (σ ⊕ Fin r)) (I : spanning_communicator_condition fun _ : Fin r' ⊕ Fin r => m + 1)
    (x : triplet_structure p (σ ⊕ Fin r) Ω) (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω) :
    ev K _ (Sum.elim x ν) (teichmuller_coefficient_extraction (p := p) (m := m) K σ r' r w Q I) =
      (linear_combination_of_evaluations p m (teichmuller_coefficient_map x ν) (index_var p m w (shift p m x Q))).coeff I := by
  classical
  set φ := ev K (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) (Sum.elim x ν) with hφ
  have hu : ∀ (v : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r') (j : ℕ), j < m + 1 →
      φ ((teichm_ller_lift p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K v).coeff j) =
        (Sum.elim x ν v).coeff j := by
    intro v j hj
    have hX : (teichm_ller_lift p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K v).coeff j =
        X (⟨(v, j), hj⟩ : tree_node_tree_pullback_submodule fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) := by
      simp only [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichm_ller_lift, WittVector.coeff_mk, hj, ↓reduceDIte]
      rfl
    rw [hX, hφ]
    exact entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev_coeff (p := p) (K := K) (Sum.elim x ν) _
  have hcols : (fun l k => (φ : _ →+* Ω)
      (teichmuller_coefficient_map (teichmuller_lift_inl (p := p) (m := m) K σ r' r) (teichmuller_lift_inr K σ r' r) l k)) =
      teichmuller_coefficient_map x ν := by
    funext l k
    rcases k with a | k
    · simp only [teichmuller_coefficient_map, Sum.elim_inl, teichmuller_lift_inl, teichmuller_lift_inr, RingHom.coe_coe, map_mul]
      rw [hu _ 0 (Nat.succ_pos m), hu _ 0 (Nat.succ_pos m)]
      rfl
    · simp only [teichmuller_coefficient_map, Sum.elim_inr, teichmuller_lift_inl, RingHom.coe_coe]
      split_ifs
      · rw [hu _ 0 (Nat.succ_pos m)]
        rfl
      · exact map_zero _
  have hshift : shift p m (triplet_structure.map (φ : _ →+* Ω) (teichmuller_lift_inl (p := p) (m := m) K σ r' r)) Q =
      shift p m x Q := by
    refine shift_well_defined_on_l (fun l j hj => ?_) Q
    simp only [triplet_structure.map, teichmuller_lift_inl, WittVector.map_coeff, RingHom.coe_coe]
    rw [hu _ j hj]
    rfl
  have h1 : φ (teichmuller_coefficient_extraction (p := p) (m := m) K σ r' r w Q I) =
      ((linear_combination_of_evaluations p m (teichmuller_coefficient_map (teichmuller_lift_inl (p := p) (m := m) K σ r' r) (teichmuller_lift_inr K σ r' r))
        (index_var p m w (shift p m (teichmuller_lift_inl K σ r' r) Q))).map (φ : _ →+* Ω)).coeff I :=
    (coeff_map _ _ _).symm
  rw [h1, ring_hom_commutes_with_bilinear_sum, truncation_commutes_with_ring_hom, ring_hom_aeval_commute_algebraic_number_theory_minkowski φ, hshift, hcols]

lemma norm_ball_monotone_teichmuller_lift_norm_bounds {ι K : Type} [CommRing K] {dep : ι → ℕ} {γ γ' : ℝ} (h : γ ≤ γ')
    {f : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} (hf : f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ) : f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ' := by
  rw [mem_closed_sublevel_iff] at hf ⊢
  exact fun a ha => (hf a ha).trans h

omit [Fact p.Prime] in
lemma ghost_component_nonneg {ι : Type} {dep : ι → ℕ} (a : spanning_communicator_condition dep) :
    0 ≤ degree_2 p (1 : ι → ℝ) a := by
  rw [degree_2, Finsupp.weight_apply]
  exact Finset.sum_nonneg fun v _ => by
    simp only [Pi.one_apply, one_mul, dvd_map, nsmul_eq_mul]
    positivity

lemma one_in_filtered_module_at_zero {ι K : Type} [CommRing K] {dep : ι → ℕ} :
    (1 : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 0 := by
  rw [mem_closed_sublevel_iff]
  intro a ha
  have : a = 0 := by
    have h1 : (1 : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) = monomial 0 1 := rfl
    rw [h1] at ha
    simpa using support_monomial_subset ha
  subst this
  simp [degree_2]

lemma norm_ball_power {ι K : Type} [CommRing K] {dep : ι → ℕ} {γ : ℝ} {f : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}
    (hf : f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ) (n : ℕ) : f ^ n ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (n * γ) := by
  induction n with
  | zero => simpa using one_in_filtered_module_at_zero
  | succ n ih =>
    rw [pow_succ]
    have := mem_set_mul_add_grade ih hf
    convert this using 2
    push_cast
    ring

lemma teichmuller_X_norm_bound_teichmuller_lift_norm_bounds {ι K : Type} [CommRing K] (v : tree_node_tree_pullback_submodule fun _ : ι => m + 1)
    (boolean_component_weight : v.1.2 = 0) : (X v : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ι => m + 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (1 / (p : ℝ) ^ m) := by
  rw [mem_closed_sublevel_iff]
  intro a ha
  have : a = Finsupp.single v 1 := by simpa using support_monomial_subset ha
  subst this
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [degree_2, Finsupp.weight_apply, Finsupp.sum_single_index, Pi.one_apply, one_mul, dvd_map, boolean_component_weight,
    one_smul, zero_add, pow_one, zero_smul]
  rw [pow_succ]
  field_simp
  rfl

lemma norm_ball_product_coeff {ι κ K : Type} [CommRing K] {dep : ι → ℕ}
    {F G : main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) fun _ : κ => m + 1} {γ γ' : ℝ} (hF : ∀ b, F.coeff b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ)
    (hG : ∀ b, G.coeff b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ') : ∀ b, (F * G).coeff b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (γ + γ') := by
  classical
  intro b
  rw [coeff_mul]
  exact Submodule.sum_mem _ fun x _ => mem_set_mul_add_grade (hF _) (hG _)

lemma one_coeff_in_norm_ball_zero {ι κ K : Type} [CommRing K] {dep : ι → ℕ} :
    ∀ b, (1 : main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) fun _ : κ => m + 1).coeff b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 0 := by
  classical
  intro b
  rw [coeff_one]
  split_ifs
  · exact one_in_filtered_module_at_zero
  · exact Submodule.zero_mem _

lemma norm_ball_witt_power_coeff {ι κ K : Type} [CommRing K] {dep : ι → ℕ}
    {F : main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) fun _ : κ => m + 1} {γ : ℝ} (hF : ∀ b, F.coeff b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ) (n : ℕ) :
    ∀ b, (F ^ n).coeff b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (n * γ) := by
  induction n with
  | zero => simpa using one_coeff_in_norm_ball_zero (p := p) (m := m)
  | succ n ih =>
    rw [pow_succ]
    intro b
    have := norm_ball_product_coeff ih hF b
    convert this using 2
    push_cast
    ring

lemma norm_ball_witt_finite_product {ι κ K α : Type} [CommRing K] {dep : ι → ℕ}
    (s : Finset α) (F : α → main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) fun _ : κ => m + 1) (γ : α → ℝ)
    (hF : ∀ i ∈ s, ∀ b, (F i).coeff b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (γ i)) :
    ∀ b, (∏ i ∈ s, F i).coeff b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_coeff_in_norm_ball_zero (p := p) (m := m)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact norm_ball_product_coeff (hF i (Finset.mem_insert_self i s))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

lemma teichmuller_lift_preserves_norm {K σ : Type} [Field K] {r' r : ℕ} {γ : ℝ}
    {f : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : σ ⊕ Fin r => m + 1} (hf : f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ) :
    ev K _ (teichmuller_lift_inl (p := p) (m := m) K σ r' r) f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ := by
  let φ : (tree_node_tree_pullback_submodule fun _ : σ ⊕ Fin r => m + 1) →
      tree_node_tree_pullback_submodule fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1 :=
    fun v => ⟨(.inl v.1.1, v.1.2), v.2⟩
  have hφ : Function.Injective φ := by
    intro v w h
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    simp only [φ, Prod.mk.injEq, Sum.inl.injEq] at h'
    exact Prod.ext h'.1 h'.2
  have he : ev K _ (teichmuller_lift_inl (p := p) (m := m) K σ r' r) f = rename φ f := by
    have : ev K _ (teichmuller_lift_inl (p := p) (m := m) K σ r' r) = rename φ := by
      apply MvPolynomial.algHom_ext
      intro v
      rw [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev_coeff, rename_X]
      simp only [teichmuller_lift_inl, entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichm_ller_lift, WittVector.coeff_mk]
      split_ifs with h
      · rfl
      · exact absurd v.2 h
    rw [this]
  classical
  rw [he, mem_closed_sublevel_iff]
  rw [mem_closed_sublevel_iff] at hf
  intro a ha
  rw [support_rename_of_injective hφ, Finset.mem_image] at ha
  obtain ⟨c, hc, rfl⟩ := ha
  refine le_trans (le_of_eq ?_) (hf c hc)
  simp only [degree_2, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  rfl

lemma iterated_eval_coeff_bound {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (d : ℕ)
    (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ι => m + 1) (hQ : ∀ b ∈ Q.support, ∀ l, iterated_power_tower_bounded_height_finiteness p b l ≤ (d + 1) * p ^ m)
    (a : spanning_communicator_condition fun _ : ι => m + 1) :
    entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.D p K a Q ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (((card ι * (d + 1) : ℕ) : ℝ) - degree_2 p 1 a) := by
  rw [mem_closed_sublevel_iff]
  intro c hc
  obtain ⟨b, hb, h_const_apply⟩ := derivation_support_bound hc
  rw [weight_one_eval_formula, weight_one_eval_formula]
  have hsum : ∑ i, iterated_power_tower_bounded_height_finiteness p b i = ∑ i, iterated_power_tower_bounded_height_finiteness p c i + ∑ i, iterated_power_tower_bounded_height_finiteness p a i := by
    rw [h_const_apply]; simp [Finset.sum_add_distrib]
  have hb' : ∑ i, iterated_power_tower_bounded_height_finiteness p b i ≤ card ι * ((d + 1) * p ^ m) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset ι) (iterated_power_tower_bounded_height_finiteness p b) ((d + 1) * p ^ m)
      (fun i _ => hQ b hb i)
    simpa using this
  have hp : (0 : ℝ) < (p : ℝ) ^ m := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  rw [div_le_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
  have h1 : ((∑ i, iterated_power_tower_bounded_height_finiteness p c i : ℕ) : ℝ) + ((∑ i, iterated_power_tower_bounded_height_finiteness p a i : ℕ) : ℝ) ≤
      ((card ι * ((d + 1) * p ^ m) : ℕ) : ℝ) := by
    exact_mod_cast hsum ▸ hb'
  push_cast at h1 ⊢
  nlinarith

lemma coeff_zero_in_ball {ι K : Type} [Field K] (i : ι) :
    (teichm_ller_lift p (fun _ : ι => m + 1) K i).coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (1 / (p : ℝ) ^ m) := by
  have : (teichm_ller_lift p (fun _ : ι => m + 1) K i).coeff 0 = X ⟨(i, 0), Nat.succ_pos m⟩ := by
    simp [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichm_ller_lift, WittVector.coeff_mk]
  rw [this]
  exact teichmuller_X_norm_bound_teichmuller_lift_norm_bounds _ rfl

lemma frobenius_coeff_in_ball {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ}
    (l : σ ⊕ Fin r) (k : Fin r' ⊕ Fin r) :
    teichmuller_coefficient_map (teichmuller_lift_inl (p := p) (m := m) K σ r' r) (teichmuller_lift_inr K σ r' r) l k ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (2 / (p : ℝ) ^ m) := by
  rcases k with a | k
  · have := mem_set_mul_add_grade (coeff_zero_in_ball (p := p) (m := m) (K := K) (Sum.inl l))
      (coeff_zero_in_ball (p := p) (m := m) (K := K) (Sum.inr (l, a)))
    refine norm_ball_monotone_teichmuller_lift_norm_bounds (le_of_eq ?_) this
    ring
  · simp only [teichmuller_coefficient_map, Sum.elim_inr]
    split_ifs
    · refine norm_ball_monotone_teichmuller_lift_norm_bounds ?_ (coeff_zero_in_ball (p := p) (m := m) (K := K) _)
      have : (0 : ℝ) ≤ 1 / (p : ℝ) ^ m := by positivity
      have h2 : 2 / (p : ℝ) ^ m = 2 * (1 / (p : ℝ) ^ m) := by ring
      linarith
    · exact Submodule.zero_mem _

omit [Fact p.Prime] in
lemma coeff_product_in_ball {ι κ K : Type} [CommRing K] {dep : ι → ℕ} {γ : ℝ} {c : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}
    (hc : c ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ) (w : tree_node_tree_pullback_submodule fun _ : κ => m + 1) (b : spanning_communicator_condition fun _ : κ => m + 1) :
    (C c * X w : main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) fun _ : κ => m + 1).coeff b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ := by
  classical
  rw [coeff_C_mul, coeff_X]
  split_ifs
  · rw [mul_one]; exact hc
  · rw [mul_zero]; exact Submodule.zero_mem _

lemma sum_frobenius_coeff_bound {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ}
    (v : tree_node_tree_pullback_submodule fun _ : σ ⊕ Fin r => m + 1) (b : spanning_communicator_condition fun _ : Fin r' ⊕ Fin r => m + 1) :
    (∑ k, C (teichmuller_coefficient_map (teichmuller_lift_inl (p := p) (m := m) K σ r' r) (teichmuller_lift_inr K σ r' r) v.1.1 k ^
        p ^ v.1.2) * (X ⟨(k, v.1.2), v.2⟩ : main_hypotheses_bundle_automorphic_transfer_framework_2 _ fun _ : Fin r' ⊕ Fin r => m + 1)).coeff b ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (2 * dvd_map p v) := by
  rw [coeff_sum]
  refine Submodule.sum_mem _ fun k _ => coeff_product_in_ball ?_ _ _
  refine norm_ball_monotone_teichmuller_lift_norm_bounds (le_of_eq ?_) (norm_ball_power (frobenius_coeff_in_ball v.1.1 k) _)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [dvd_map]
  push_cast
  rw [pow_succ, pow_succ]
  field_simp

lemma eval_frobenius_coeff_bound {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ} {θ : ℝ}
    (F : main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) fun _ : σ ⊕ Fin r => m + 1)
    (hF : ∀ a, F.coeff a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (θ - degree_2 p 1 a)) (total_coeff_degree : ∀ a ∈ F.support, degree_2 p 1 a ≤ θ)
    (I : spanning_communicator_condition fun _ : Fin r' ⊕ Fin r => m + 1) :
    (linear_combination_of_evaluations p m (teichmuller_coefficient_map (teichmuller_lift_inl (p := p) (m := m) K σ r' r) (teichmuller_lift_inr K σ r' r))
      F).coeff I ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (2 * θ) := by
  classical
  rw [F.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [linear_combination_of_evaluations, aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  have H_product_rule := norm_ball_witt_finite_product (p := p) (m := m) (K := K) a.support _ (fun v => a v * (2 * dvd_map p v))
    (fun v _ => norm_ball_witt_power_coeff (sum_frobenius_coeff_bound (K := K) (σ := σ) (r' := r') (r := r) v) (a v))
  have hC : ∀ b, (C (F.coeff a) : main_hypotheses_bundle_automorphic_transfer_framework_2 _ fun _ : Fin r' ⊕ Fin r => m + 1).coeff b ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (θ - degree_2 p 1 a) := by
    intro b
    rw [coeff_C]
    split_ifs
    · exact hF a
    · exact Submodule.zero_mem _
  have := norm_ball_product_coeff hC H_product_rule I
  refine norm_ball_monotone_teichmuller_lift_norm_bounds ?_ this
  have hsum : ∑ v ∈ a.support, (a v : ℝ) * (2 * dvd_map p v) = 2 * degree_2 p 1 a := by
    simp only [degree_2, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hsum]
  have := total_coeff_degree a ha
  linarith

lemma derivative_coeff_bound_teichmuller_lift_norm_bounds {K σ : Type} [Field K] [Fintype σ] [DecidableEq σ] {r' r : ℕ}
    (D w : ℕ) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (σ ⊕ Fin r))
    (hQ : ∀ a ∈ Q.support, ∀ l, iterated_power_tower_bounded_height_finiteness p a l ≤ (D + 1) * p ^ m)
    (I : spanning_communicator_condition fun _ : Fin r' ⊕ Fin r => m + 1) :
    teichmuller_coefficient_extraction (p := p) (m := m) K σ r' r w Q I ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (3 * (card (σ ⊕ Fin r) * (D + 1)) : ℕ) := by
  classical
  have h_siegel_exists : (0 : ℝ) ≤ ((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) := by positivity
  have hF : ∀ a, (index_var p m w (shift p m (teichmuller_lift_inl (p := p) (m := m) K σ r' r) Q)).coeff a ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) - degree_2 p 1 a) := by
    intro a
    rw [index_var, coeff_weightedHomogeneousComponent]
    split_ifs
    · rw [shift_coeff_derivative]
      exact teichmuller_lift_preserves_norm (iterated_eval_coeff_bound D Q hQ a)
    · exact Submodule.zero_mem _
  have total_coeff_degree : ∀ a ∈ (index_var p m w (shift p m (teichmuller_lift_inl (p := p) (m := m) K σ r' r) Q)).support,
      degree_2 p 1 a ≤ ((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) := by
    intro a ha
    have kernel_nonzero := mem_support_iff.mp ha
    have h := hF a
    rw [mem_closed_sublevel_iff] at h
    obtain ⟨c, hc⟩ : ((index_var p m w (shift p m (teichmuller_lift_inl (p := p) (m := m) K σ r' r) Q)).coeff
        a).support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun h => kernel_nonzero (support_eq_empty.mp h)
    have := h c hc
    have := ghost_component_nonneg (p := p) c
    linarith
  refine norm_ball_monotone_teichmuller_lift_norm_bounds ?_ (eval_frobenius_coeff_bound _ hF total_coeff_degree I)
  push_cast
  push_cast at h_siegel_exists
  linarith

lemma frobenius_identity_matrix {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S]
    (P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1) :
    linear_combination_of_evaluations p m (fun l k : ι => if l = k then (1 : S) else 0) P = P := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h : linear_combination_of_evaluations p m (fun l k : ι => if l = k then (1 : S) else 0) = AlgHom.id S _ := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [linear_combination_of_evaluations, aeval_X, AlgHom.id_apply]
    rw [Finset.sum_eq_single v.1.1]
    · simp
      rfl
    · intro k _ hk
      simp [Ne.symm hk, hp]
    · simp
  rw [h]
  rfl

lemma nonvanishing_frobenius_determinant (hInv : quotient_map_properties) {K Ω σ κ : Type} [Field K] [CharP K p] [Field Ω]
    [Algebra K Ω] [Finite σ] [DecidableEq σ] [Fintype κ] {r' r : ℕ}
    (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (σ ⊕ Fin r)) (x : triplet_structure p (σ ⊕ Fin r) Ω) (A : σ ⊕ Fin r → κ → Ω)
    (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω) (w : ℕ) (hx : ∀ l, (x l).coeff 0 ≠ 0)
    (hw : weighted_homogeneous_support_condition p m w (shift p m x Q)) (group_action_jet_smoothness : wit_poly_jacobian_solvability p m K x fun l k => (x l).coeff 0 * A l k)
    (h_deformation : ∀ z : σ → Ω, ∃ (b : κ → Ω) (b' : Fin r' → Ω),
      ∀ s, z s = ∑ k, A (.inl s) k * b k + ∑ a, (ν (.inl s, a)).coeff 0 * b' a)
    (hP : index_var p m w (shift p m x Q) ≠ 0) :
    linear_combination_of_evaluations p m (teichmuller_coefficient_map x ν) (index_var p m w (shift p m x Q)) ≠ 0 := by
  have := Fintype.ofFinite σ
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  intro hT
  apply hP
  choose sign_form anticommutator_eq_scalar h_place_height using fun l' : σ ⊕ Fin r => h_deformation fun s =>
    (if (Sum.inl s : σ ⊕ Fin r) = l' then (1 : Ω) else 0) / (x (.inl s)).coeff 0
  let main_structure_valuation_subgroup_factorization : Fin r' ⊕ Fin r → σ ⊕ Fin r → Ω := fun a l' => Sum.elim (fun a => anticommutator_eq_scalar l' a)
    (fun k => (if (Sum.inr k : σ ⊕ Fin r) = l' then (1 : Ω) else 0) / (x (.inr k)).coeff 0 -
      ∑ a, (ν (.inr k, a)).coeff 0 * anticommutator_eq_scalar l' a - ∑ k', A (.inr k) k' * sign_form l' k') a
  let b : κ → σ ⊕ Fin r → Ω := fun k l' => sign_form l' k
  have derivative_support_uniqueness : ∀ l l', (if l = l' then (1 : Ω) else 0) = ∑ a, teichmuller_coefficient_map x ν l a * main_structure_valuation_subgroup_factorization a l' +
      ∑ k, algebraMap Ω Ω ((x l).coeff 0 * A l k) * b k l' := by
    intro l l'
    rcases l with s | k
    · have h := h_place_height l' s
      have hx0 := hx (.inl s)
      simp only [teichmuller_coefficient_map, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, main_structure_valuation_subgroup_factorization, b,
        reduceCtorEq, ite_false, zero_mul, Finset.sum_const_zero, add_zero,
        Algebra.algebraMap_self, RingHom.id_apply]
      have e1 : ∑ a, (x (.inl s)).coeff 0 * (ν (.inl s, a)).coeff 0 * anticommutator_eq_scalar l' a +
          ∑ k, (x (.inl s)).coeff 0 * A (.inl s) k * sign_form l' k = (x (.inl s)).coeff 0 *
          (∑ k, A (.inl s) k * sign_form l' k + ∑ a, (ν (.inl s, a)).coeff 0 * anticommutator_eq_scalar l' a) := by
        simp only [mul_add, Finset.mul_sum, mul_assoc]
        ring
      rw [e1, ← h]
      field_simp
    · have hx0 := hx (.inr k)
      simp only [teichmuller_coefficient_map, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, main_structure_valuation_subgroup_factorization, b,
        Algebra.algebraMap_self, RingHom.id_apply, Sum.inr.injEq, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      field_simp
      simp only [Finset.mul_sum, mul_assoc]
      ring
  have key := hInv p m K Ω (σ ⊕ Fin r) κ (σ ⊕ Fin r) Q x (fun l k => (x l).coeff 0 * A l k) w hw
    group_action_jet_smoothness Ω (fun l l' => ∑ a, teichmuller_coefficient_map x ν l a * main_structure_valuation_subgroup_factorization a l') b
  have h_sum_elim_eq : (fun l a => ∑ a', teichmuller_coefficient_map x ν l a' * main_structure_valuation_subgroup_factorization a' a +
      ∑ k, algebraMap Ω Ω ((fun l k => (x l).coeff 0 * A l k) l k) * b k a) =
      fun l k => if l = k then (1 : Ω) else 0 := by
    funext l a
    exact (derivative_support_uniqueness l a).symm
  rw [h_sum_elim_eq, Algebra.algebraMap_self, MvPolynomial.map_id, frobenius_identity_matrix, ← frobenius_map_composition_teichmuller_lift_norm_bounds, hT, map_zero] at key
  exact key
end Section

end bounded_height_framework.V.four_distinct_indices.teichmuller_lift_norm_bounds
