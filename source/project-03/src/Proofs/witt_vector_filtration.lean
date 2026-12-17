module
public import Proofs.witt_vector_determinant
public import Proofs.witt_vector_coefficients_9
public import Proofs.witt_vector_valuation_rename
public import Auxiliary.witt_teichmuller_twist

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section Filtration
variable {σ S : Type} [CommRing S]

private def filter_ideal_mv_poly (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (MvPolynomial σ S) where
  F x :=
    { carrier := {f | ∀ β, f.coeff β ∈ Φ.F x}
      zero_mem' := fun β => by rw [MvPolynomial.coeff_zero]; exact zero_mem _
      add_mem' := fun hf hg β => by rw [MvPolynomial.coeff_add]; exact add_mem (hf β) (hg β)
      neg_mem' := fun hf β => by rw [coeff_neg]; exact neg_mem (hf β) }
  one := fun β => by
    classical
    rw [coeff_one]
    split_ifs
    exacts [Φ.one, zero_mem _]
  mul := fun hf hg β => by
    classical
    rw [coeff_mul]
    exact sum_mem fun x _ => Φ.mul (hf _) (hg _)

private theorem graded_valuation_monotone {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} (hm : Monotone Φ.F) : Monotone (filter_ideal_mv_poly (σ := σ) Φ).F :=
  fun _ _ h _ hf β => hm h (hf β)

private theorem ideal_contains_C_image {p : ℕ} [Fact p.Prime] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {γ : ℤ} {m : ℕ} {a : WittVector p S}
    (ha : valuation_weight_filtration.coeff_in_filter_scaled Φ γ m a) : valuation_weight_filtration.coeff_in_filter_scaled (filter_ideal_mv_poly (σ := σ) Φ) γ m (WittVector.map (C : S →+* MvPolynomial σ S) a) :=
  fun j hj β => by
    classical
    rw [WittVector.map_coeff, coeff_C]
    split_ifs
    exacts [ha j hj, zero_mem _]
end Filtration

section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem finsupp_reindex_invariance {N m : ℕ} (j₁ j₂ : Fin N) (I : grid_index_type fun _ : Fin 2 => m + 1) :
    field_extension_degree p 1 (Finsupp.mapDomain (reindex_to_two_vars m j₁ j₂) I) = field_extension_degree p 1 I := by
  unfold field_extension_degree
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
  rfl

private theorem ghost_norm_monotone {ι : Type} {dep : ι → ℕ} {γ γ' : ℝ} (h : γ ≤ γ') : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ' :=
  fun _ hQ => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

private theorem norm_set_submultiplicative {ι : Type} {dep : ι → ℕ} (γ γ' : ℝ) :
    weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ' ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (γ + γ') :=
  Submodule.mul_le.2 fun _ ha _ hb => norm_set_mul ha hb

private theorem aeval_preserves_homogeneity_height_and_lattice_definitions {σ τ : Type} {h : MvPolynomial σ K} {δ : ℕ} (hh : h.IsHomogeneous δ)
    (g : σ → MvPolynomial τ K) (hg : ∀ i, (g i).IsHomogeneous 1) : (aeval g h).IsHomogeneous δ := by
  rw [h.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial, Finsupp.prod]
  have total_coeff_degree : ∑ i ∈ d.support, 1 * d i = δ := by
    have := hh (mem_support_iff.1 hd)
    rw [← this, Finsupp.weight_apply, Finsupp.sum]
    simp
  have h1 := (isHomogeneous_C (σ := τ) (h.coeff d)).mul
    (IsHomogeneous.prod d.support (fun i => g i ^ d i) (fun i => 1 * d i) fun i _ => (hg i).pow (d i))
  rw [zero_add, total_coeff_degree] at h1
  simpa [algebraMap_eq] using h1
end Lemmas


section h_section_41
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem ev_coeff_zero_pow {ι S : Type} [CommRing S] [Algebra K S] {m : ℕ} (u : tree_truncation_data p ι S) (h : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) u (map_stab p (fun _ : ι => m + 1) K h) = aeval (fun l => (u l).coeff 0 ^ p ^ m) h := by
  rw [map_stab, ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f h) (funext fun l => ?_)
  have e : (teichm_ller_lift p (fun _ : ι => m + 1) K l).coeff 0 = X (⟨(l, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule fun _ : ι => m + 1) := by
    simp [teichm_ller_lift]
    rfl
  rw [map_pow, e, Nat.add_sub_cancel]
  exact congrArg (· ^ p ^ m) (ev_coeff_at_X (K := K) u _)

private theorem witt_vector_mul_coeff_agree_height_and_lattice_definitions {R : Type} [CommRing R] {n : ℕ} {a b : WittVector p R} (c : WittVector p R)
    (h : ∀ j < n, a.coeff j = b.coeff j) {k : ℕ} (hk : k < n) : (a * c).coeff k = (b * c).coeff k := by
  have ht : WittVector.truncate n a = WittVector.truncate n b := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i i.2
  have h2 : WittVector.truncate n (a * c) = WittVector.truncate n (b * c) := by rw [map_mul, map_mul, ht]
  have h3 := congrArg (fun x => TruncatedWittVector.coeff (⟨k, hk⟩ : Fin n) x) h2
  simpa only [WittVector.coeff_truncate] using h3
end h_section_41

def bounded_degree_filtration_existence : Prop :=
  ∀ S N₁ : ℕ, ∃ κ : ℕ, κ + 1 ≤ (N₁ + 1) ^ 2 ^ S ∧ ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : computable_with_exp_bound K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ weight_eq_submodule p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ map_stab p dep K h ∈ ideal_from_degree_bound p (2 * S) Q

theorem opaque_main_theorem_combining_hypotheses (h_applied_2 : bounded_degree_filtration_existence) (hC : main_divisibility_proposition_height_and_lattice_definitions) (hR : interpolation_conditions_proposition) (hE : derivative_evaluation_identity_height_and_lattice_definitions) (hI : height_reduction_proposition) : main_theorem_statement_height_and_lattice_definitions := by
  intro p _ K _ _ _ ι _ _ N m partition_product_lift y hN hy hp P₀ γ hP0 h_prime_bound hγ topologically_generates hNN j₁ j₂ hj
  have monomial_map_eq : Monotone (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F := witt_filtration_valuation_bound.elementary_sym_monotone
  obtain ⟨huni, h_bound_7, scaled_eval_bound_2, height_bound_bilinear⟩ := hR p K ι N m y hN hy
  choose! c h_is_integral_27 h_height_bound_43 hc0 using fun j (h : j ≠ j₁) => height_bound_bilinear j₁ j h
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  set ξ := witt_determinant_height_and_lattice_definitions p K m y j₁ with hξ
  set t := ξ.coeff 0 with ht
  set h_xi_succ := teichmuller_geometric_partial_sum p (m + 1) ξ with h_choose_19
  let s : Fin N → WittVector p (MvPolynomial (tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) (computable_with_exp_bound K fun _ : ι => m + 1)) :=
    teichm_ller_lift p (fun _ : Fin N => m + 1) (computable_with_exp_bound K fun _ : ι => m + 1)
  let w_filtered_indices := Finset.univ.filter fun j : Fin N => j ≠ j₁ ∧ j ≠ j₂
  let floor_scaled_decay : WittVector p (computable_with_exp_bound K fun _ : ι => m + 1) →+*
      WittVector p (MvPolynomial (tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) (computable_with_exp_bound K fun _ : ι => m + 1)) := WittVector.map C
  let a : Fin (N - 1) → WittVector p (MvPolynomial (tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) (computable_with_exp_bound K fun _ : ι => m + 1)) :=
    fun b => floor_scaled_decay (c j₂ b) + ∑ j ∈ w_filtered_indices, floor_scaled_decay h_xi_succ * s j * floor_scaled_decay (c j b)
  let z := witt_interpolation p K (tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) m N y a
  have hz : ∀ i, z i = floor_scaled_decay (∑ b, c j₂ b * teichm_ller_lift p (fun _ : ι => m + 1) K (y b i)) +
      ∑ j ∈ w_filtered_indices, floor_scaled_decay h_xi_succ * s j * floor_scaled_decay (∑ b, c j b * teichm_ller_lift p (fun _ : ι => m + 1) K (y b i)) := by
    intro i
    simp only [z, witt_interpolation, a, floor_scaled_decay, map_sum, map_mul, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
      Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
  have j_ne_j1_j2 : ∀ j ∈ w_filtered_indices, j ≠ j₁ ∧ j ≠ j₂ := fun j hj => (Finset.mem_filter.1 hj).2
  have h_zj2_eq : z j₂ = floor_scaled_decay ξ := by
    rw [hz, h_height_bound_43 j₂ hj.symm j₂ hj.symm, if_pos rfl, Finset.sum_eq_zero fun j integral_closure_radical => ?_, add_zero]
    rw [h_height_bound_43 j (j_ne_j1_j2 j integral_closure_radical).1 j₂ hj.symm, if_neg (Ne.symm (j_ne_j1_j2 j integral_closure_radical).2), map_zero, mul_zero]
  have h_cross_block : ∀ i, i ≠ j₁ → i ≠ j₂ → z i = floor_scaled_decay (ξ * h_xi_succ) * s i := by
    intro i hi1 norm_inv_two_i_complex_le_one
    rw [hz, h_height_bound_43 j₂ hj.symm i hi1, if_neg norm_inv_two_i_complex_le_one, map_zero, zero_add, Finset.sum_eq_single i]
    · rw [h_height_bound_43 i hi1 i hi1, if_pos rfl, map_mul]
      ring
    · intro j integral_closure_radical hji
      rw [h_height_bound_43 j (j_ne_j1_j2 j integral_closure_radical).1 i hi1, if_neg (Ne.symm hji), map_zero, mul_zero]
    · intro mem_iunion_witness
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi1, norm_inv_two_i_complex_le_one⟩) mem_iunion_witness
  have hs : ∀ v : tree_node_tree_pullback_submodule (fun _ : Fin N => m + 1), (s v.1.1).coeff v.1.2 = X v := by
    intro v
    simp only [s, teichm_ller_lift, WittVector.coeff_mk, dif_pos v.2] <;> rfl
  have coeff_complex_height_bound : ∀ v : tree_node_tree_pullback_submodule (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v := by
    intro v h1 h2
    rw [h_cross_block _ h1 h2]
    simp only [floor_scaled_decay]
    rw [witt_vector_mul_coeff_agree_height_and_lattice_definitions (b := WittVector.map C (WittVector.teichmuller p t ^ (m + 1))) _ (fun j hj => ?_) v.2]
    · rw [map_pow, WittVector.map_teichmuller, ← map_pow (WittVector.teichmuller p), valuation_weight_filtration.teichmuller_times_witt_coeff, hs,
        ← map_pow, ← map_pow, ← pow_mul]
    · rw [WittVector.map_coeff, WittVector.map_coeff]
      exact congrArg C (teichmuller_power_coefficient_agreement_holds p _ (m + 1) ξ j hj)
  have h_pos_expr : ∀ x, WittVector.map constantCoeff (floor_scaled_decay x) = x := by
    intro x
    ext n
    simp [floor_scaled_decay, WittVector.map_coeff]
  have hs0 : ∀ j, WittVector.map constantCoeff (s j) = 0 := by
    intro j
    refine WittVector.ext fun n => ?_
    simp only [s, teichm_ller_lift, WittVector.map_coeff, WittVector.coeff_mk, WittVector.zero_coeff]
    split_ifs
    · exact constantCoeff_X (R := computable_with_exp_bound K fun _ : ι => m + 1) _
    · exact map_zero _
  have h_map_sum_2 : WittVector.map constantCoeff (z j₁) = ∑ b, c j₂ b * teichm_ller_lift p (fun _ : ι => m + 1) K (y b j₁) := by
    rw [hz, map_add, h_pos_expr, map_sum]
    simp only [map_mul, h_pos_expr, hs0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have h_valuation_cond_2 := h_bound_7 j₁
  have height_of_finite_family_nonneg : t ∈ (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F ((N - 1 : ℕ) : ℤ) := by
    simpa using h_valuation_cond_2 0 (Nat.zero_le _)
  have h_coeff_in_filter_3 : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((m : ℤ) * ((N - 1 : ℕ) : ℤ)) m h_xi_succ := by
    rw [h_choose_19, teichmuller_geometric_partial_sum]
    refine valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun i hi => ?_
    have hi' : i < m + 1 := Finset.mem_range.1 hi
    have h1 := (valuation_weight_filtration.coeff_in_filter_scaled.trunc_mk_coeff1 (p := p) (m := m) height_of_finite_family_nonneg).pow (m + 1 - 1 - i)
    have hsub : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
        (ξ - WittVector.teichmuller p t) := by
      rw [sub_eq_add_neg]
      exact h_valuation_cond_2.add (valuation_weight_filtration.coeff_in_filter_scaled.trunc_mk_coeff1 height_of_finite_family_nonneg).int_neg_primrec
    have h2 := hsub.int_neg_primrec.pow i
    have e : (m + 1 - 1 - i : ℕ) + i = m := by omega
    exact (h1.mul h2).approx_eq_gamma (by rw [← add_mul, ← Nat.cast_add, e])
  have h_sym_in_implies : ∀ j, valuation_weight_filtration.coeff_in_filter_scaled (filter_ideal_mv_poly (σ := tree_node_tree_pullback_submodule fun _ : Fin N => m + 1)
      (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ)) 0 m (s j) := by
    have hX1 : ∀ (v : tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) (β : grid_index_type fun _ : Fin N => m + 1),
        (X v : MvPolynomial (tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) (computable_with_exp_bound K fun _ : ι => m + 1)).coeff β ∈
          (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F 0 := by
      classical
      intro v β
      rw [coeff_X']
      split_ifs
      · exact (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ).one
      · exact zero_mem _
    intro j k _
    show ∀ β, _
    intro β
    simp only [s, teichm_ller_lift, WittVector.coeff_mk]
    split_ifs with hk
    · simpa using hX1 ⟨(j, k), hk⟩ β
    · simp
  have haI : ∀ b, valuation_weight_filtration.coeff_in_filter_scaled (filter_ideal_mv_poly (σ := tree_node_tree_pullback_submodule fun _ : Fin N => m + 1)
      (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ)) (((m + 1) * (N - 1) : ℕ) : ℤ) m (a b) := by
    intro b
    have hm' := graded_valuation_monotone (σ := tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) monomial_map_eq
    refine valuation_weight_filtration.coeff_in_filter_scaled.add ?_ (valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun j integral_closure_radical => ?_)
    · have h0 : (0 : ℤ) ≤ ((N - 1 : ℕ) : ℤ) := by positivity
      have h1 : (0 : ℤ) ≤ (m : ℤ) := by positivity
      exact (ideal_contains_C_image (h_is_integral_27 j₂ hj.symm b)).mono hm' (by push_cast; nlinarith)
    · exact (((ideal_contains_C_image h_coeff_in_filter_3).mul (h_sym_in_implies j)).mul (ideal_contains_C_image (h_is_integral_27 j (j_ne_j1_j2 j integral_closure_radical).1 b))).approx_eq_gamma (by push_cast; ring)
  obtain ⟨h_pairing_le_theta, hex⟩ := hI p K N m j₁ j₂ hj P₀
  obtain ⟨b₀, h_b0_prop, b_zero_exists, hPb⟩ := hex hP0
  set w := outside_set_log_norm_sum m j₁ j₂ p b₀ with hw
  set polynomial_growth_closure := two_variable_coeff m j₁ j₂ K b₀ P₀ with rho_def_proof
  let u : Fin 2 → WittVector p (computable_with_exp_bound K fun _ : ι => m + 1) := ![∑ b, c j₂ b * teichm_ller_lift p (fun _ : ι => m + 1) K (y b j₁), ξ]
  have hK1 : ∀ I₂ : grid_index_type fun _ : Fin 2 => m + 1, field_extension_degree p 1 I₂ ≤ 4 * m →
      t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (D p K I₂ polynomial_growth_closure) ∈
        topologically_generates * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ) := by
    intro I₂ hI₂
    have key := hE p K (computable_with_exp_bound K fun _ : ι => m + 1) N m j₁ j₂ hj P₀ b₀ h_b0_prop b_zero_exists u t z (by simpa [u] using h_map_sum_2)
      (by simpa [u, floor_scaled_decay] using h_zj2_eq) coeff_complex_height_bound I₂
    rw [← hw, ← rho_def_proof] at key
    rw [← key]
    refine hC p K ι N m y _ γ topologically_generates ?_ ?_ (tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) ((m + 1) * (N - 1)) a
      (fun b j hj β => haI b j hj β) b₀
    · have h1 := derivative_mem_valuation_set_graded_ideal_witt_constructions_3 (ω := 1) (Finsupp.mapDomain (reindex_to_two_vars m j₁ j₂) I₂) h_prime_bound
      refine mem_closed_sublevel_iff.2 fun a' ha' => ?_
      rw [mem_valuation_set_iff_val_eq.1 h1 a' ha']
      have := finsupp_nonneg_degree_nonneg (p := p) (ω := (1 : Fin N → ℝ)) (fun _ => zero_le_one) (Finsupp.mapDomain (reindex_to_two_vars m j₁ j₂) I₂)
      linarith
    · intro a'
      exact hNN a' _ (by rw [finsupp_reindex_invariance]; exact hI₂)
  have hγ' := h_pairing_le_theta b₀ γ h_b0_prop h_prime_bound
  rw [← hw, ← rho_def_proof] at hγ'
  have h_has_fderiv_3 : (0 : ℝ) < p := by exact_mod_cast hp0
  have hpne : (p : ℝ) ≠ 0 := h_has_fderiv_3.ne'
  have log_sum_bound_4 : 0 ≤ γ - (w : ℝ) * p / (p : ℝ) ^ (m + 1) := by
    obtain ⟨a', ha'⟩ := MvPolynomial.support_nonempty.2 hPb
    rw [← mem_valuation_set_iff_val_eq.1 hγ' a' ha']
    exact finsupp_nonneg_degree_nonneg (fun _ => zero_le_one) a'
  have hw0 : (0 : ℝ) ≤ (w : ℝ) * p / (p : ℝ) ^ (m + 1) := by positivity
  obtain ⟨κ, from_membership, hκ⟩ := h_applied_2 (2 * m) partition_product_lift
  have transfer_prop_a : (partition_product_lift + 1) ^ 2 ^ (2 * m) ≤ (2 * partition_product_lift + 2) ^ 4 ^ m := by
    rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
    exact Nat.pow_le_pow_left (by omega) _
  have hkp : κ < p := by unfold auxiliary_degree_bound_height_and_lattice_definitions at hp; omega
  obtain ⟨h₀, δ₀, hh₀, h_delta_bound_2, hδ₀, kappa_witness⟩ := hκ p hkp K (Fin 2) (fun _ => m + 1) polynomial_growth_closure _
    (fun _ => Nat.le_add_left 1 m) (by simp) hPb hγ' (by linarith)
  have hgr := filtration_membership_span_decomposition hγ' (algebra_map_homogeneous_degree_bound (fun _ => Nat.le_add_left 1 m) h_delta_bound_2) kappa_witness
  have hu : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N : ℕ) : ℤ) m (u l) := by
    intro l
    fin_cases l
    · show valuation_weight_filtration.coeff_in_filter_scaled _ ((N : ℕ) : ℤ) m (∑ b, c j₂ b * teichm_ller_lift p (fun _ : ι => m + 1) K (y b j₁))
      exact valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun b _ => ((h_is_integral_27 j₂ hj.symm b).mul (huni _)).approx_eq_gamma
        (show ((N - 1 : ℕ) : ℤ) + 1 = ((N : ℕ) : ℤ) by omega)
    · show valuation_weight_filtration.coeff_in_filter_scaled _ ((N : ℕ) : ℤ) m ξ
      exact h_valuation_cond_2.mono monomial_map_eq (show ((N - 1 : ℕ) : ℤ) ≤ ((N : ℕ) : ℤ) by omega)
  have log_bound : t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (map_stab p (fun _ : Fin 2 => m + 1) K h₀) ∈
      topologically_generates * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ + (N : ℝ) * δ₀) := by
    have hsub : Submodule.span K {x | ∃ I : grid_index_type fun _ : Fin 2 => m + 1, field_extension_degree p 1 I ≤ 2 * ((2 * m : ℕ) : ℝ) ∧
        ∃ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin 2 => m + 1) K 1 δ₀, x = D p K I polynomial_growth_closure * A} ≤
        Submodule.comap ((LinearMap.mulLeft K (t ^ ((m + 1) * w))).comp (ev K (fun _ : Fin 2 => m + 1) u).toLinearMap)
          (topologically_generates * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ + (N : ℝ) * δ₀)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I₂, hI₂, A, hA, rfl⟩
      show t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (D p K I₂ polynomial_growth_closure * A) ∈
        topologically_generates * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ + (N : ℝ) * δ₀)
      rw [map_mul, ← mul_assoc]
      have h1 := hK1 I₂ (by push_cast at hI₂ ⊢; linarith)
      have h2 : ev K (fun _ : Fin 2 => m + 1) u A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1 ((N : ℕ) * (δ₀ : ℝ)) :=
        witt_filtration_valuation_bound.eval_maps_valuation_set (fun _ => le_rfl) hu hA
      have h3 := Submodule.mul_mem_mul h1 h2
      rw [mul_assoc] at h3
      exact (Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul ha (norm_set_submultiplicative _ _ hb)) h3
    exact hsub hgr
  have homogeneous_form_eval_diophantine_approximation_main_2 : ev K (fun _ : Fin 2 => m + 1) u (map_stab p (fun _ : Fin 2 => m + 1) K h₀) =
      aeval ![-map_stab p (fun _ : ι => m + 1) K (determinant_polynomial_height_and_lattice_definitions K y j₂), map_stab p (fun _ : ι => m + 1) K (determinant_polynomial_height_and_lattice_definitions K y j₁)] h₀ := by
    rw [ev_coeff_zero_pow]
    refine congrArg (fun f => aeval f h₀) (funext fun l => ?_)
    fin_cases l
    · show (∑ b, c j₂ b * teichm_ller_lift p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 ^ p ^ m =
        -map_stab p (fun _ : ι => m + 1) K (determinant_polynomial_height_and_lattice_definitions K y j₂)
      rw [hc0 j₂ hj.symm, scaled_eval_bound_2 j₂, neg_pow, neg_one_pow_char_pow, neg_one_mul]
    · show ξ.coeff 0 ^ p ^ m = map_stab p (fun _ : ι => m + 1) K (determinant_polynomial_height_and_lattice_definitions K y j₁)
      rw [scaled_eval_bound_2 j₁]
  have hP : 0 < p ^ m := pow_pos hp0 m
  have hdm := Nat.div_add_mod ((m + 1) * w + p ^ m - 1) (p ^ m)
  have infimum_related_value := Nat.mod_lt ((m + 1) * w + p ^ m - 1) hP
  set E := ((m + 1) * w + p ^ m - 1) / p ^ m with disc_formula
  have h_witness_60 : w ≤ partition_product_lift * p ^ m := by
    have pm_intertwining : (0 : ℝ) < (p : ℝ) ^ m := pow_pos h_has_fderiv_3 m
    have e : (w : ℝ) * p / (p : ℝ) ^ (m + 1) = w / (p : ℝ) ^ m := by
      rw [pow_succ]
      field_simp
    have h1 : (w : ℝ) / (p : ℝ) ^ m ≤ partition_product_lift := by linarith
    rw [div_le_iff₀ pm_intertwining] at h1
    exact_mod_cast h1
  have mul_le_scaled_4 : (m + 1) * w ≤ (m + 1) * (partition_product_lift * p ^ m) := Nat.mul_le_mul_left _ h_witness_60
  have fourier_parity : (m + 1) * w ≤ p ^ m * E ∧ p ^ m * E - (m + 1) * w < p ^ m ∧ E ≤ (m + 1) * partition_product_lift := by
    have e : p ^ m * ((m + 1) * partition_product_lift + 1) = (m + 1) * (partition_product_lift * p ^ m) + p ^ m := by ring
    have h3 : p ^ m * E < p ^ m * ((m + 1) * partition_product_lift + 1) := by
      rw [e]
      generalize ((m + 1) * w + p ^ m - 1) % p ^ m = r at hdm infimum_related_value
      generalize p ^ m * E = bounded_growth_conditions at hdm ⊢
      generalize (m + 1) * (partition_product_lift * p ^ m) = Y at mul_le_scaled_4 ⊢
      generalize (m + 1) * w = X at hdm mul_le_scaled_4
      generalize p ^ m = P at hdm infimum_related_value hP ⊢
      omega
    refine ⟨?_, ?_, Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h3)⟩
    · generalize ((m + 1) * w + p ^ m - 1) % p ^ m = r at hdm infimum_related_value
      generalize p ^ m * E = bounded_growth_conditions at hdm ⊢
      generalize (m + 1) * w = X at hdm ⊢
      generalize p ^ m = P at hdm infimum_related_value hP ⊢
      omega
    · generalize ((m + 1) * w + p ^ m - 1) % p ^ m = r at hdm infimum_related_value
      generalize p ^ m * E = bounded_growth_conditions at hdm ⊢
      generalize (m + 1) * w = X at hdm ⊢
      generalize p ^ m = P at hdm infimum_related_value hP ⊢
      omega
  obtain ⟨fourier_parity, implies_euclidean_plane, lie_adj_intertwining⟩ := fourier_parity
  refine ⟨X 0 ^ E * aeval ![-X 1, X 0] h₀, E + δ₀, ?_, ?_, ?_, ?_⟩
  · have hinv : aeval ![(X 1 : MvPolynomial (Fin 2) K), -X 0] (aeval ![(-X 1 : MvPolynomial (Fin 2) K), X 0] h₀) = h₀ := by
      rw [← AlgHom.comp_apply, comp_aeval]
      have e : (fun i : Fin 2 => aeval ![(X 1 : MvPolynomial (Fin 2) K), -X 0]
          (![(-X 1 : MvPolynomial (Fin 2) K), X 0] i)) = (X : Fin 2 → MvPolynomial (Fin 2) K) := by
        funext i
        fin_cases i <;> simp
      rw [e, aeval_X_left_apply]
    refine mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) fun h0 => hh₀ ?_
    rw [← hinv, h0, map_zero]
  · refine (isHomogeneous_X_pow (0 : Fin 2) E).mul (aeval_preserves_homogeneity_height_and_lattice_definitions h_delta_bound_2 _ fun i => ?_)
    fin_cases i
    · simpa using (isHomogeneous_X K (1 : Fin 2)).neg
    · simpa using isHomogeneous_X K (0 : Fin 2)
  · unfold auxiliary_degree_bound_height_and_lattice_definitions
    generalize (2 * partition_product_lift + 2) ^ 4 ^ m = B at transfer_prop_a ⊢
    generalize (partition_product_lift + 1) ^ 2 ^ (2 * m) = B' at from_membership transfer_prop_a
    generalize (m + 1) * partition_product_lift = adic_valuation_splitting at lie_adj_intertwining ⊢
    omega
  · have eval_rename_sum_inr_eq_aeval_map : ∀ H : MvPolynomial (Fin 2) K, map_stab p (fun _ : ι => m + 1) K (aeval ![determinant_polynomial_height_and_lattice_definitions K y j₁, determinant_polynomial_height_and_lattice_definitions K y j₂] H) =
        aeval ![map_stab p (fun _ : ι => m + 1) K (determinant_polynomial_height_and_lattice_definitions K y j₁), map_stab p (fun _ : ι => m + 1) K (determinant_polynomial_height_and_lattice_definitions K y j₂)] H := by
      intro H
      rw [← AlgHom.comp_apply, comp_aeval]
      refine congrArg (fun f => aeval f H) (funext fun i => ?_)
      fin_cases i <;> simp
    have bounded_rational_projection_from_linear_map : aeval ![map_stab p (fun _ : ι => m + 1) K (determinant_polynomial_height_and_lattice_definitions K y j₁), map_stab p (fun _ : ι => m + 1) K (determinant_polynomial_height_and_lattice_definitions K y j₂)]
        (aeval ![(-X 1 : MvPolynomial (Fin 2) K), X 0] h₀) =
        aeval ![-map_stab p (fun _ : ι => m + 1) K (determinant_polynomial_height_and_lattice_definitions K y j₂), map_stab p (fun _ : ι => m + 1) K (determinant_polynomial_height_and_lattice_definitions K y j₁)] h₀ := by
      rw [← AlgHom.comp_apply, comp_aeval]
      refine congrArg (fun f => aeval f h₀) (funext fun i => ?_)
      fin_cases i <;> simp
    rw [eval_rename_sum_inr_eq_aeval_map, map_mul, map_pow, aeval_X, bounded_rational_projection_from_linear_map, ← homogeneous_form_eval_diophantine_approximation_main_2]
    simp only [Matrix.cons_val_zero]
    rw [scaled_eval_bound_2 j₁, ← hξ, ← ht, ← pow_mul, ← Nat.sub_add_cancel fourier_parity, pow_add, mul_assoc]
    set r := p ^ m * E - (m + 1) * w with hr
    have pred_trace : t ^ r ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1 ((r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1))) := by
      have h1 := witt_filtration_valuation_bound.mem_weighted_set_from_filtration (fun _ => le_rfl) height_of_finite_family_nonneg
      rw [witt_filtration_valuation_bound.weight_univ_eq_one, Int.cast_natCast] at h1
      exact pow_mem_valuation_set_graded_ideal_witt_constructions_2 h1 _
    have total_coeff_degree : (((m + 1) * (N - 1) : ℕ) : ℝ) * γ + (N : ℝ) * δ₀ +
        (r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)) ≤ (auxiliary_linear_bound_height_and_lattice_definitions N m partition_product_lift : ℝ) := by
      have pm_intertwining : (0 : ℝ) < (p : ℝ) ^ m := pow_pos h_has_fderiv_3 m
      have h_r_le_r_prime : (r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)) ≤ ((N - 1 : ℕ) : ℝ) := by
        have e : (r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)) = ((N - 1 : ℕ) : ℝ) * (r / (p : ℝ) ^ m) := by
          rw [pow_succ]
          field_simp
        have h5 : (r : ℝ) / (p : ℝ) ^ m ≤ 1 := by
          rw [div_le_one pm_intertwining]
          exact_mod_cast implies_euclidean_plane.le
        rw [e]
        exact mul_le_of_le_one_right (by positivity) h5
      have h_nonneg_product_7 : (m + 1) * (N - 1) * partition_product_lift + N * auxiliary_degree_bound_height_and_lattice_definitions m partition_product_lift + (N - 1) ≤ auxiliary_linear_bound_height_and_lattice_definitions N m partition_product_lift := by
        unfold auxiliary_linear_bound_height_and_lattice_definitions
        have h2 : (m + 1) * (N - 1) ≤ 4 * N * (m + 1) := by
          have := Nat.sub_le N 1
          nlinarith
        have h3 : N ≤ 4 * N * (m + 1) := by nlinarith
        have reduction_coordinate_height_dichotomy : (m + 1) * (N - 1) * partition_product_lift ≤ 4 * N * (m + 1) * partition_product_lift := Nat.mul_le_mul_right _ h2
        have h7 : N * auxiliary_degree_bound_height_and_lattice_definitions m partition_product_lift ≤ 4 * N * (m + 1) * auxiliary_degree_bound_height_and_lattice_definitions m partition_product_lift := Nat.mul_le_mul_right _ h3
        have z_sub_x_ne_zero : N - 1 ≤ 4 * N * (m + 1) := (Nat.sub_le N 1).trans h3
        have e : 4 * N * (m + 1) * (auxiliary_degree_bound_height_and_lattice_definitions m partition_product_lift + partition_product_lift + 1) =
            4 * N * (m + 1) * auxiliary_degree_bound_height_and_lattice_definitions m partition_product_lift + 4 * N * (m + 1) * partition_product_lift + 4 * N * (m + 1) := by ring
        rw [e]
        linarith
      have degree_ineq : ((((m + 1) * (N - 1) * partition_product_lift + N * auxiliary_degree_bound_height_and_lattice_definitions m partition_product_lift + (N - 1) : ℕ)) : ℝ) ≤ auxiliary_linear_bound_height_and_lattice_definitions N m partition_product_lift := by
        exact_mod_cast h_nonneg_product_7
      have h_k_delta_bound_2 : (δ₀ : ℝ) ≤ auxiliary_degree_bound_height_and_lattice_definitions m partition_product_lift := by
        have : δ₀ ≤ auxiliary_degree_bound_height_and_lattice_definitions m partition_product_lift := by unfold auxiliary_degree_bound_height_and_lattice_definitions; linarith
        exact_mod_cast this
      have h_coeff_vanishes_2 : (((m + 1) * (N - 1) : ℕ) : ℝ) * γ ≤ (((m + 1) * (N - 1) : ℕ) : ℝ) * partition_product_lift :=
        mul_le_mul_of_nonneg_left hγ (by positivity)
      have h_power_bound : (N : ℝ) * δ₀ ≤ N * auxiliary_degree_bound_height_and_lattice_definitions m partition_product_lift := mul_le_mul_of_nonneg_left h_k_delta_bound_2 (by positivity)
      push_cast at degree_ineq h_coeff_vanishes_2 ⊢
      linarith
    have hle : topologically_generates * (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1 ((((m + 1) * (N - 1) : ℕ) : ℝ) * γ + (N : ℝ) * δ₀) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1 ((r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)))) ≤
        topologically_generates * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1 (auxiliary_linear_bound_height_and_lattice_definitions N m partition_product_lift : ℝ) :=
      Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul ha (((norm_set_submultiplicative _ _).trans (ghost_norm_monotone total_coeff_degree)) hb)
    have h4 := Submodule.mul_mem_mul log_bound pred_trace
    rw [mul_assoc] at h4
    rw [show t ^ r * (t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (map_stab p (fun _ : Fin 2 => m + 1) K h₀)) =
      t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (map_stab p (fun _ : Fin 2 => m + 1) K h₀) * t ^ r from
      mul_comm _ _]
    exact hle h4

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
