module

public import Proofs.eventually_fixed_dual_module

@[expose] public section

open Filter Module Submodule
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.Top
variable {p : ℕ} [Fact p.Prime]

abbrev multiplicative_submultiplicative (p : ℕ) [Fact p.Prime] := Submodule (ZMod p) (finsupp_zmod_p p)
abbrev row_update_single (d : finsupp_zmod_p p) : multiplicative_submultiplicative p := span (ZMod p) {d}
abbrev submodule_finite_support_basis (p : ℕ) [Fact p.Prime] (s : Finset ℕ) : multiplicative_submultiplicative p :=
  Finsupp.supported (ZMod p) (ZMod p) (s : Set ℕ)
abbrev A (p : ℕ) [Fact p.Prime] (n : ℕ) : multiplicative_submultiplicative p := submodule_finite_support_basis p (Finset.range n)

theorem supported_membership_iff {s : Finset ℕ} {v : finsupp_zmod_p p} : v ∈ submodule_finite_support_basis p s ↔ ∀ i ∉ s, v i = 0 :=
  Finsupp.mem_supported' _ _
theorem mem_bounded_degree_iff_epsilon_choice_greedy_basis {n : ℕ} {v : finsupp_zmod_p p} : v ∈ A p n ↔ ∀ i ≥ n, v i = 0 := by simp [supported_membership_iff]
theorem coeff_map_id (i : ℕ) (v : finsupp_zmod_p p) : dual_eval_map p i v = v i := rfl
instance (s : Finset ℕ) : FiniteDimensional (ZMod p) (submodule_finite_support_basis p s) := by
  rw [submodule_finite_support_basis, Finsupp.supported_eq_span_single]
  exact FiniteDimensional.span_of_finite _ (s.finite_toSet.image _)
theorem supported_empty_is_bot_epsilon_choice_greedy_basis_3 : submodule_finite_support_basis p ∅ = ⊥ := by rw [submodule_finite_support_basis, Finset.coe_empty, Finsupp.supported_empty]
theorem supported_insert_decomposition (i : ℕ) (s : Finset ℕ) :
    submodule_finite_support_basis p (insert i s) = row_update_single (e p i) ⊔ submodule_finite_support_basis p s := by
  rw [submodule_finite_support_basis, submodule_finite_support_basis, Finset.coe_insert, Set.insert_eq, Finsupp.supported_union]
  congr 1
  rw [Finsupp.supported_eq_span_single, Set.image_singleton]
  rfl
theorem basis_mem_supported_iff {i : ℕ} {s : Finset ℕ} : e p i ∈ submodule_finite_support_basis p s ↔ i ∈ s := by
  simp [supported_membership_iff, e, Finsupp.single_apply]; grind
theorem supported_kernel_intersection (s : Finset ℕ) (i : ℕ) :
    submodule_finite_support_basis p s ⊓ LinearMap.ker (dual_eval_map p i) = submodule_finite_support_basis p (s.erase i) := by
  ext v; simp [supported_membership_iff, coeff_map_id]; grind
theorem eventually_in_admissible_subspace (v : finsupp_zmod_p p) : ∀ᶠ n in atTop, v ∈ A p n :=
  ((eventually_all_finset v.support).2 fun i _ => eventually_gt_atTop i).mono fun _ hn =>
    mem_bounded_degree_iff_epsilon_choice_greedy_basis.2 fun i hi => by_contra fun h => (hn i (Finsupp.mem_support_iff.2 h)).not_ge hi
theorem eventually_contains_finite_dim_subspace_epsilon_choice_greedy_basis_3 (B : multiplicative_submultiplicative p) [FiniteDimensional (ZMod p) B] : ∀ᶠ n in atTop, B ≤ A p n := by
  obtain ⟨S, hS⟩ := Module.Finite.iff_fg.1 ‹FiniteDimensional (ZMod p) B›
  filter_upwards [(eventually_all_finset S).2 fun v _ => eventually_in_admissible_subspace v] with n hn
  exact hS ▸ span_le.2 fun v boolean_component_weight => hn v boolean_component_weight

theorem adjoin_vector_increases_dim_by_one {B : multiplicative_submultiplicative p} [FiniteDimensional (ZMod p) B] {d : finsupp_zmod_p p} (hd : d ∉ B) :
    (finrank (ZMod p) ↥(row_update_single d ⊔ B) : ℝ) = finrank (ZMod p) B + 1 := by
  have h0 : d ≠ 0 := fun h => hd (h ▸ B.zero_mem)
  have := Submodule.finrank_sup_add_finrank_inf_eq (row_update_single d) B
  rw [disjoint_iff.1 ((disjoint_span_singleton' h0).2 hd).symm, finrank_bot,
    finrank_span_singleton h0] at this
  norm_cast; omega
theorem span_meet_kernel_eq_subspace {B : multiplicative_submultiplicative p} {d : finsupp_zmod_p p} {φ : complex_structure_matrix p} (hd : d ∈ B) (h : φ d ≠ 0) :
    row_update_single d ⊔ B ⊓ LinearMap.ker φ = B := by
  refine le_antisymm (sup_le ((span_singleton_le_iff_mem _ _).2 hd) inf_le_left) fun v boolean_component_weight => ?_
  have hw : v - (φ v / φ d) • d ∈ B ⊓ LinearMap.ker φ :=
    mem_inf.2 ⟨B.sub_mem boolean_component_weight (B.smul_mem _ hd), by simp [div_mul_cancel₀ _ h]⟩
  simpa using add_mem (mem_sup_left (smul_mem _ (φ v / φ d) (mem_span_singleton_self d)))
    (mem_sup_right hw)
theorem kernel_intersection_dim_decreases_by_one_epsilon_choice_greedy_basis_3 {B : multiplicative_submultiplicative p} [FiniteDimensional (ZMod p) B] {d : finsupp_zmod_p p} {φ : complex_structure_matrix p}
    (hd : d ∈ B) (h : φ d ≠ 0) :
    (finrank (ZMod p) B : ℝ) = finrank (ZMod p) ↥(B ⊓ LinearMap.ker φ) + 1 := by
  have := adjoin_vector_increases_dim_by_one (B := B ⊓ LinearMap.ker φ) (d := d) fun h' => h (mem_inf.1 h').2
  rwa [span_meet_kernel_eq_subspace hd h] at this
theorem span_membership_asymmetry {C : multiplicative_submultiplicative p} {u v : finsupp_zmod_p p} (hu : u ∉ C) (boolean_component_weight : v ∉ row_update_single u ⊔ C) :
    u ∉ row_update_single v ⊔ C := fun h => boolean_component_weight <| by
  have key (w : finsupp_zmod_p p) : row_update_single w ⊔ C = span (ZMod p) (insert w (C : Set (finsupp_zmod_p p))) := by
    rw [span_insert, span_eq]
  rw [key] at h ⊢
  exact mem_span_insert_exchange h (by rwa [span_eq])
theorem induction_from_shifted_base {P : multiplicative_submultiplicative p → Prop} {C B : multiplicative_submultiplicative p} [FiniteDimensional (ZMod p) B] (le : C ≤ B)
    (base : P C) (step : ∀ D d, D ≤ B → d ∈ B → d ∉ D → P D → P (row_update_single d ⊔ D)) : P B := by
  suffices H : ∀ n D, D ≤ B → P D → finrank (ZMod p) B - finrank (ZMod p) D = n → P B from
    H _ C le base rfl
  intro n
  induction n with
  | zero => exact fun D hD hP hn => eq_of_le_of_finrank_le hD (by omega) ▸ hP
  | succ n ih =>
    intro D hD hP hn
    have := finiteDimensional_of_le hD
    obtain ⟨d, d_le_b, h_finrank_pos⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hD fun h => by subst h; omega)
    have hle := sup_le ((span_singleton_le_iff_mem _ _).2 d_le_b) hD
    have h2 := adjoin_vector_increases_dim_by_one h_finrank_pos
    norm_cast at h2
    have h3 : finrank (ZMod p) ↥(row_update_single d ⊔ D) ≤ finrank (ZMod p) B := finrank_mono hle
    exact ih _ hle (step D d hD d_le_b h_finrank_pos hP) (by rw [h2] at h3 ⊢; omega)

theorem nonzero_element_has_nonvanishing_functional {B : multiplicative_submultiplicative p} [FiniteDimensional (ZMod p) B] {d : finsupp_zmod_p p} (hd : d ∉ B) :
    ∃ φ : complex_structure_matrix p, is_nonzero_vanishing_eventually p φ ∧ φ d = 1 ∧ ∀ v ∈ B, φ v = 0 := by
  let b := Module.finBasis (ZMod p) B
  have h_deformation : span (ZMod p) (Set.range fun i => (b i : finsupp_zmod_p p)) = B := by
    have := congrArg (Submodule.map B.subtype) b.span_eq
    rwa [map_span, ← Set.range_comp, Submodule.map_top, range_subtype] at this
  have hw : LinearIndependent (ZMod p) (Fin.cons d fun i => (b i : finsupp_zmod_p p) :
      Fin (finrank (ZMod p) B + 1) → finsupp_zmod_p p) :=
    linearIndependent_finCons.2 ⟨b.linearIndependent.map' B.subtype B.ker_subtype, by rwa [h_deformation]⟩
  obtain ⟨φ, hφ, h⟩ := dual_basis_exists_for_independent _ hw
  have hB : span (ZMod p) (Set.range fun i => (b i : finsupp_zmod_p p)) ≤ LinearMap.ker (φ 0) :=
    span_le.2 <| by rintro _ ⟨i, rfl⟩; simpa [(Fin.succ_ne_zero i).symm] using h 0 i.succ
  exact ⟨φ 0, hφ 0, by simpa using h 0 0, fun v boolean_component_weight => hB (by rwa [h_deformation])⟩
theorem eventually_disjoint_from_finite_set {B : multiplicative_submultiplicative p} [FiniteDimensional (ZMod p) B] {d : finsupp_zmod_p p} (hd : d ∉ B) :
    ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = d ∧
      ∀ᶠ n in atTop, ∀ v ∈ B.map (g⁻¹).1.toLinearMap, (swap_as_eventually_basis_fixing_element p 0 n).1 v = v := by
  obtain ⟨φ, hφ, h_phi_4, h_bound_on_o⟩ := nonzero_element_has_nonvanishing_functional hd
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.exists_extension_mod_p_pow ![d] ![φ] (by simpa using hφ) (by simpa using h_phi_4)
  simp at hg
  refine ⟨g, hg.1, ?_⟩
  filter_upwards [eventually_contains_finite_dim_subspace_epsilon_choice_greedy_basis_3 (B.map (g⁻¹).1.toLinearMap)] with n hn v boolean_component_weight
  have cons_le_sum_pairs : v 0 = 0 := by
    obtain ⟨w, hw, rfl⟩ := mem_map.1 boolean_component_weight
    exact (hg.2 ▸ h_bound_on_o w hw : twist_by_subgroup_element g (dual_eval_map p 0) w = 0)
  have v_none_eq_x : v n = 0 := mem_bounded_degree_iff_epsilon_choice_greedy_basis.1 (hn boolean_component_weight) n le_rfl
  ext j; simp [swap_as_eventually_basis_fixing_element, finsupp_perm_as_gl_element, Equiv.swap_apply_def]; grind
theorem pair_sum_bound {u v : finsupp_zmod_p p} (boolean_component_weight : v ≠ 0) (hu : u ∉ row_update_single v) :
    ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v := by
  obtain ⟨φ, hφ, h_matrix_identity_3⟩ := dual_basis_exists_for_independent ![u, v] <| linearIndependent_fin2.2 ⟨by simpa using boolean_component_weight,
    fun a h => hu (by simp at h; exact h ▸ smul_mem _ a (mem_span_singleton_self v))⟩
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.exists_extension_mod_p_pow _ φ hφ h_matrix_identity_3
  simp [Fin.forall_fin_two] at hg
  exact ⟨g, hg.1.1, hg.2.1⟩

def lift_matrix_invariance (B : multiplicative_submultiplicative p) : Subgroup (eventually_basis_fixing_subgroup p) where
  carrier := {g | ∀ v, g.1 v ∈ B ↔ v ∈ B}
  mul_mem' hg hh v := (hg _).trans (hh v)
  one_mem' _ := Iff.rfl
  inv_mem' {g} hg v := by simpa using (hg ((g⁻¹).1 v)).symm
private theorem eventually_comap_leq_subspace (g : eventually_basis_fixing_subgroup p) :
    ∀ᶠ n in atTop, A p n ≤ (A p n).comap g.1.toLinearMap := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (show ∀ᶠ n in atTop, g.1 (e p n) = e p n from g.2)
  filter_upwards [eventually_contains_finite_dim_subspace_epsilon_choice_greedy_basis_3 ((A p N).map g.1.toLinearMap)] with n hn
  conv_lhs => rw [A, submodule_finite_support_basis, Finsupp.supported_eq_span_single]
  refine span_le.2 ?_
  rintro _ ⟨i, hi, rfl⟩
  show g.1 (e p i) ∈ A p n
  rcases lt_or_ge i N with epsilon_bound_v2 | epsilon_bound_v2
  · exact hn (mem_map_of_mem (basis_mem_supported_iff.2 (Finset.mem_range.2 epsilon_bound_v2)))
  · rw [hN i epsilon_bound_v2]; exact basis_mem_supported_iff.2 hi
theorem eventually_in_stabilizer (g : eventually_basis_fixing_subgroup p) : ∀ᶠ n in atTop, g ∈ lift_matrix_invariance (A p n) := by
  filter_upwards [eventually_comap_leq_subspace g, eventually_comap_leq_subspace g⁻¹] with n h₁ h₂
  exact fun v => ⟨fun boolean_component_weight => g.1.symm_apply_apply v ▸ h₂ boolean_component_weight, fun boolean_component_weight => h₁ boolean_component_weight⟩
theorem stabilizer_implies_map_eq_self {B : multiplicative_submultiplicative p} {g : eventually_basis_fixing_subgroup p} (hg : g ∈ lift_matrix_invariance B) : B.map g.1.toLinearMap = B :=
  le_antisymm (map_le_iff_le_comap.2 fun v => (hg v).2) fun v boolean_component_weight =>
    mem_map.2 ⟨g.1.symm v, (hg _).1 (by simpa using boolean_component_weight), by simp⟩
theorem submodule_map_inf_compatibility {B : multiplicative_submultiplicative p} {g : eventually_basis_fixing_subgroup p} (hg : g ∈ lift_matrix_invariance B) (φ : complex_structure_matrix p) :
    (B ⊓ LinearMap.ker φ).map g.1.toLinearMap = B ⊓ LinearMap.ker (twist_by_subgroup_element g φ) := by
  rw [map_inf _ g.1.injective, stabilizer_implies_map_eq_self hg, map_equiv_eq_comap_symm, twist_by_subgroup_element, LinearMap.ker_comp]

end entropy_decomposition_determinant.probabilistic_independence_bounds.Top
