import Proofs.subspace_codimension_orbit
import Proofs.function_class_preservation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.auxiliary_structure_parametric_polynomial_construction_3
open Matrix Set almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure Module
open automorphic_forms.complex_factorization (separation_iff_pointwise filter_set_subset_of_base)
variable {D D' E : data_bundle_almost_complex_lattice_automorphic} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {x : vec_2 D.n ℝ} {y : vec_2 D'.n ℝ} {G : nat_le_mul_class E.n}

variable (e) in
def proj_first_component (G : nat_le_mul_class E.n) : nat_le_mul_class D.n := (G.comap (matrix_sum_linear_map ℚ e)).map (LinearMap.fst ℚ _ _)
variable (e) in
def proj_second_component (G : nat_le_mul_class E.n) : nat_le_mul_class D'.n := (G.comap (matrix_sum_linear_map ℚ e)).comap (LinearMap.inr ℚ _ _)
theorem mem_proj_first_iff_exists {a} : a ∈ proj_first_component e G ↔ ∃ b, vec_concat e a b ∈ G := ⟨fun ⟨p, u, k⟩ => ⟨p.2, k ▸ u⟩, fun ⟨b, u⟩ => ⟨(a, b), u, rfl⟩⟩
theorem mem_proj_second_iff {b} : b ∈ proj_second_component e G ↔ vec_concat e 0 b ∈ G := Iff.rfl
theorem linear_map_commutes_with_pairing (φ : ℝ →ₗ[ℚ] ℚ) : φ ∘ vec_concat e x y = vec_concat e (φ ∘ x) (φ ∘ y) := sum_embedding_map_commutes x y φ
theorem mem_span_proj_second_iff : y ∈ real_span_lie (proj_second_component e G) ↔ vec_concat e 0 y ∈ real_span_lie G := by
  simp only [L.toR_mem_span_toR, linear_map_commutes_with_pairing, mem_proj_second_iff]
  exact forall_congr' fun φ => by rw [show φ ∘ (0 : vec_2 D.n ℝ) = 0 from funext fun _ => φ.map_zero]
theorem mem_span_proj_first_iff_exists : x ∈ real_span_lie (proj_first_component e G) ↔ ∃ y, vec_concat e x y ∈ real_span_lie G := by
  refine ⟨fun u => ?_, fun ⟨y, u⟩ => L.toR_mem_span_toR.2 fun φ => mem_proj_first_iff_exists.2 ⟨_, linear_map_commutes_with_pairing φ ▸ L.toR_mem_span_toR.1 u φ⟩⟩
  obtain ⟨p, a, b⟩ := (L.real_span_le_iff (W := ((real_span_lie G).comap (matrix_sum_linear_map ℝ e)).map (LinearMap.fst ℝ _ _))).2 (fun a u =>
    let ⟨b, u⟩ := mem_proj_first_iff_exists.1 u; ⟨(int_to_rat_coe a, int_to_rat_coe b), (congrArg (· ∈ real_span_lie G) (block_diag_rat_cast a b)).mp (L.coe_mem_real_span u), rfl⟩) u
  exact ⟨p.2, b ▸ a⟩
variable (e) in
def fiber_set_bounded_dependence_structure (x : vec_2 D.n ℝ) (W : Set (vec_2 E.n ℝ)) : Set (vec_2 D'.n ℝ) := {y | vec_concat e x y ∈ W}
variable (e) in
def pair_set_bounded_dependence_structure (Z : Set (vec_2 D.n ℝ)) (V : Set (vec_2 D'.n ℝ)) : Set (vec_2 E.n ℝ) := {z | ∃ x ∈ Z, ∃ y ∈ V, z = vec_concat e x y}
theorem mem_pair_set_iff {Z V} : vec_concat e x y ∈ pair_set_bounded_dependence_structure e Z V ↔ x ∈ Z ∧ y ∈ V :=
  ⟨fun ⟨_, a, _, b, k⟩ => let ⟨c, d⟩ := (sum_embedding_injective _ _ _ _).1 k; ⟨c ▸ a, d ▸ b⟩, fun u => ⟨_, u.1, _, u.2, rfl⟩⟩
variable (e) in
def units_product_hom : gl_int D.n × gl_int D'.n →* gl_int E.n :=
  MonoidHom.mk' (fun p => pair_height_add e p.1 p.2) fun p q => Units.ext (map_mul (make_tuple ℤ e) (p.1.1, p.2.1) (q.1.1, q.2.1))
variable (e) in
def subgroup_pairing_condition (Γ : Subgroup (gl_int D.n)) (Γ' : Subgroup (gl_int D'.n)) (Δ : Subgroup (gl_int E.n)) : Prop :=
  ∀ γ, γ ∈ Δ ↔ ∃ α ∈ Γ, ∃ β ∈ Γ', γ = pair_height_add e α β

variable (h : is_product_embedding e)
include h
theorem first_component_preserves_property (a : E.good_sequence_properties G (vec_concat e x y)) : D.good_sequence_properties (proj_first_component e G) x :=
  ⟨((product_domain_iff h x y).1 a.1).1, fun _ u _ v => let ⟨_, u⟩ := mem_proj_first_iff_exists.1 u; let ⟨_, v⟩ := mem_proj_first_iff_exists.1 v
    mem_proj_first_iff_exists.2 ⟨_, (congrArg (· ∈ G) (product_adjoint_mul_compat h _ _ _ _)).mp (a.2.1 _ u _ v)⟩, mem_span_proj_first_iff_exists.2 ⟨y, a.2.2⟩⟩
theorem second_component_preserves_property (a : E.good_sequence_properties G (vec_concat e x y)) : D'.compatible_tau_lie (proj_second_component e G) y ∧ fiber_set_bounded_dependence_structure e x (E.shifted_set G (vec_concat e x y)) = D'.shifted_set (proj_second_component e G) y := by
  obtain ⟨b, c⟩ := (product_domain_iff h x y).1 a.1
  refine ⟨⟨c, fun s u t v => ?_, fun s u => mem_span_proj_second_iff.2 ?_⟩, Set.ext fun t => and_congr ((product_domain_iff h x t).trans (and_iff_right b)) ?_⟩
  · have := a.2.1 _ (mem_proj_second_iff.1 u) _ (mem_proj_second_iff.1 v)
    rwa [product_adjoint_mul_compat h, mulVec_zero] at this
  · have : ad E.L ℝ _ *ᵥ _ ∈ _ := L.sub_implies_lie_sub a.2.1 _ a.2.2 _ (mem_span_proj_second_iff.1 (L.coe_mem_real_span u))
    rwa [product_adjoint_mul_compat h, mulVec_zero] at this
  · rw [sum_embedding_sub, sub_self, mem_span_proj_second_iff]
theorem pp_pair_iff_mem_prod {a b} : vec_concat e a b ∈ E.pp (vec_concat e x y) ↔ a ∈ D.pp x ∧ b ∈ D'.pp y := by
  refine ⟨fun ⟨z, k⟩ => ?_, fun ⟨⟨s, u⟩, t, v⟩ => ⟨vec_concat e s t, u ▸ v ▸ product_adjoint_mul_compat h _ _ _ _⟩⟩
  obtain ⟨s, t, rfl⟩ := sumElimReindex_surjective e z
  obtain ⟨u, v⟩ := (sum_embedding_injective _ _ _ _).1 ((product_adjoint_mul_compat h _ _ _ _).symm.trans k)
  exact ⟨⟨s, u⟩, t, v⟩
theorem discrete_spectrum_product_decomposition (a : E.good_sequence_properties G (vec_concat e x y)) : E.product_height G (vec_concat e x y) = D.product_height (proj_first_component e G) x + D'.product_height (proj_second_component e G) y := by
  let Q := (real_span_lie G ⊓ E.pp (vec_concat e x y)).comap (matrix_sum_linear_map ℝ e)
  have q : finrank ℝ ↥(real_span_lie G ⊓ E.pp (vec_concat e x y)) = finrank ℝ Q := by
    rw [← Submodule.map_comap_eq_of_surjective (f := matrix_sum_linear_map ℝ e) (fun z => let ⟨s, t, k⟩ := sumElimReindex_surjective e z; ⟨(s, t), k.symm⟩)
      (real_span_lie G ⊓ E.pp (vec_concat e x y))]
    exact (Submodule.equivMapOfInjective _ (fun p q k => Prod.ext ((sum_embedding_injective _ _ _ _).1 k).1 ((sum_embedding_injective _ _ _ _).1 k).2) Q).finrank_eq.symm
  have r := ((LinearMap.fst ℝ _ _).domRestrict Q).finrank_range_add_finrank_ker
  have r1 : Q.map (LinearMap.fst ℝ _ _) = real_span_lie (proj_first_component e G) ⊓ D.pp x := by
    refine le_antisymm (fun _ ⟨p, u, k⟩ => k ▸ ⟨mem_span_proj_first_iff_exists.2 ⟨_, u.1⟩, ((pp_pair_iff_mem_prod h).1 u.2).1⟩) fun s u => ?_
    obtain ⟨t, v⟩ := mem_span_proj_first_iff_exists.1 u.1
    have w : ad E.L ℝ _ *ᵥ ad E.L ℝ _ *ᵥ _ ∈ _ := L.sub_implies_lie_sub a.2.1 _ a.2.2 _ (L.sub_implies_lie_sub a.2.1 _ a.2.2 _ v)
    rw [product_adjoint_mul_compat h, product_adjoint_mul_compat h, L.ad_y_squared_neg_one (first_component_preserves_property h a).1 u.2] at w
    exact neg_mem_iff.1 ⟨(_, _), ⟨w, (pp_pair_iff_mem_prod h).2 ⟨neg_mem u.2, _, rfl⟩⟩, rfl⟩
  have r2 : Q ⊓ LinearMap.ker (LinearMap.fst ℝ _ _) = (real_span_lie (proj_second_component e G) ⊓ D'.pp y).map (LinearMap.inr ℝ _ _) := by
    refine le_antisymm (fun ⟨s, t⟩ u => ?_) fun _ ⟨t, u, k⟩ => k ▸ ⟨⟨mem_span_proj_second_iff.1 u.1, (pp_pair_iff_mem_prod h).2 ⟨zero_mem _, u.2⟩⟩, rfl⟩
    obtain rfl : s = 0 := u.2
    exact ⟨t, ⟨mem_span_proj_second_iff.2 u.1.1, ((pp_pair_iff_mem_prod h).1 u.1.2).2⟩, rfl⟩
  rw [LinearMap.range_domRestrict, r1, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq Q,
    Submodule.map_comap_subtype, r2, ← (Submodule.equivMapOfInjective _ LinearMap.inr_injective _).finrank_eq, ← q,
    L.finrank_meet_eq_double_dim (L.strong_implies_weak_condition a), L.finrank_meet_eq_double_dim (L.strong_implies_weak_condition (first_component_preserves_property h a)), L.finrank_meet_eq_double_dim (second_component_preserves_property h a).1] at r
  omega
theorem spectral_distortion_product_bound (a : E.good_sequence_properties G (vec_concat e x y)) : E.sd (vec_concat e x y) ≤ D.sd x + D'.product_height (proj_second_component e G ⊓ D'.minimal_sub_object y) y := by
  obtain ⟨b, c⟩ := (product_domain_iff h x y).1 a.1
  have k : E.minimal_sub_object (vec_concat e x y) ≤ ((D.minimal_sub_object x).prod (D'.minimal_sub_object y)).map (matrix_sum_linear_map ℚ e) := point_stabilizer_le_submodule ⟨a.1, by
    rintro _ ⟨p, u, rfl⟩ _ ⟨q, v, rfl⟩
    exact ⟨(_, _), ⟨(L.projection_satisfies_relation b).2.1 _ u.1 _ v.1, (L.projection_satisfies_relation c).2.1 _ u.2 _ v.2⟩, (product_adjoint_mul_compat h _ _ _ _).symm⟩,
    L.toR_mem_span_toR.2 fun φ => ⟨(_, _), ⟨L.toR_mem_span_toR.1 (L.projection_satisfies_relation b).2.2 φ, L.toR_mem_span_toR.1 (L.projection_satisfies_relation c).2.2 φ⟩, (linear_map_commutes_with_pairing φ).symm⟩⟩
  have k' : ∀ s t, vec_concat e s t ∈ E.minimal_sub_object (vec_concat e x y) → s ∈ D.minimal_sub_object x ∧ t ∈ D'.minimal_sub_object y := fun s t u =>
    let ⟨_, v, w⟩ := k u; let ⟨w_of_EE_identity, w_of_WEx_identity⟩ := (sum_embedding_injective _ _ _ _).1 w; ⟨w_of_EE_identity ▸ v.1, w_of_WEx_identity ▸ v.2⟩
  exact (discrete_spectrum_product_decomposition h (L.projection_satisfies_relation a.1)).le.trans (add_le_add (dimension_monotone_in_submodule fun s u => (mem_proj_first_iff_exists.1 u).elim fun t w => (k' s t w).1)
    (dimension_monotone_in_submodule fun t u => ⟨point_stabilizer_le_submodule a u, (k' 0 t u).2⟩))

variable {Γ : Subgroup (gl_int D.n)} {Γ' : Subgroup (gl_int D'.n)} {Δ : Subgroup (gl_int E.n)} (v : p_adic_data_structure)
include v
theorem product_relation_base : subgroup_pairing_condition e (D.tag_of 3) (D'.tag_of 3) (E.tag_of 3) := mem_special_subset_iff_pair h v.lv dvd_rfl
theorem product_extension_exists (a : galois_scheme_definitions D.L D.y₀ Γ) (a' : galois_scheme_definitions D'.L D'.y₀ Γ') : ∃ Δ, subgroup_pairing_condition e Γ Γ' Δ ∧ galois_scheme_definitions E.L E.y₀ Δ := by
  obtain ⟨a, T, t, b⟩ := a
  obtain ⟨a', T', t', b'⟩ := a'
  obtain ⟨-, R, r, c⟩ := arithmetic_condition_from_level_orbit_closure_and_subspace_codimension v.lv ((v.fintype_index E).1 3 three_pos)
  refine ⟨(Γ.prod Γ').map (units_product_hom e), fun γ => ⟨fun ⟨p, u, k⟩ => ⟨_, u.1, _, u.2, k.symm⟩, fun ⟨α, u, β, w, k⟩ =>
    ⟨(α, β), ⟨u, w⟩, k.symm⟩⟩, fun _ ⟨p, u, k⟩ => k ▸ (isometry_pair_iff h _ _).2 ⟨a _ u.1, a' _ u.2⟩, _,
    r.image2 (fun s p => s * units_product_hom e p) (t.prod t'), fun γ g => ?_⟩
  obtain ⟨s, u, k⟩ := c γ g
  obtain ⟨α, m, β, m', k⟩ := (product_relation_base h v _).1 k
  obtain ⟨i, w, l⟩ := b α (gamma_in_level3_implies_L_property v.lv m)
  obtain ⟨i', w', l'⟩ := b' β (gamma_in_level3_implies_L_property v.lv m')
  refine ⟨_, ⟨s, u, (i, i'), ⟨w, w'⟩, rfl⟩, (i, i')⁻¹ * (α, β), ⟨l, l'⟩, ?_⟩
  rw [map_mul, map_inv, _root_.mul_inv_rev, mul_assoc, k]
  rfl

variable {𝓕 : Set (vec_2 D.n ℝ → ℂ)} {𝓕' : Set (vec_2 D'.n ℝ → ℂ)} {𝓖 : Set (vec_2 E.n ℝ → ℂ)} (g : subgroup_pairing_condition e Γ Γ' Δ)
  (a : OpSubgroupStructure D Γ 𝓕) (a' : OpSubgroupStructure D' Γ' 𝓕') (b : OpSubgroupStructure E Δ 𝓖) {W : Set (vec_2 E.n ℝ)} {Z : Set (vec_2 D.n ℝ)} {V : Set (vec_2 D'.n ℝ)}
include g a' b
theorem filter_transfer_to_component (w : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation E.X 𝓖 W) (u : x ∈ D.X) : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D'.X 𝓕' (fiber_set_bounded_dependence_structure e x W) := by
  obtain ⟨c, d⟩ := separation_iff_pointwise.1 ((b.cl W).1 w).1
  refine (a'.cl _).2 ⟨separation_iff_pointwise.2 ⟨fun y t => ((product_domain_iff h x y).1 (c t)).2, fun y t n => ?_⟩, closure_eq_invariant_set.2 fun β m y t => ?_⟩
  · obtain ⟨f, f1, f2, l_fixes_vector_c⟩ := d _ ((product_domain_iff h x y).2 ⟨u, t⟩) n
    exact ⟨_, partial_fix_preserves_space_Dprime h v.ch f1 u, f2, fun s k => l_fixes_vector_c _ k⟩
  · have := b.action_preserves_membership w ((g _).2 ⟨1, one_mem _, β, m, rfl⟩) t
    rwa [action_pair_decompose, gl_rep_one] at this
theorem mem_open_map_mul (s : schneider_transcendence_height E.L E.y₀ Δ W) (f : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D'.X 𝓕' V) (l : V ⊆ fiber_set_bounded_dependence_structure e x W) (u : y ∈ V) :
    ∃ G, E.good_sequence_properties G (vec_concat e x y) ∧ W = jet_universe_contains_special_set Δ (E.shifted_set G (vec_concat e x y)) ∧ V ⊆ jet_universe_contains_special_set Γ' (D'.shifted_set (proj_second_component e G) y) := by
  obtain ⟨_, ⟨G, ⟨t, m, k⟩, rfl⟩, z⟩ := a'.gen V f _ ((to_countable {G | ∃ t, E.good_sequence_properties G (vec_concat e x t) ∧
    W = jet_universe_contains_special_set Δ (E.shifted_set G (vec_concat e x t))}).image fun G => jet_universe_contains_special_set Γ' (fiber_set_bounded_dependence_structure e x (h_omega_set E.L E.y₀ G))) (by
      rintro _ ⟨G, ⟨t, m, -⟩, rfl⟩
      simp only [(membership_gives_decomposition m).2, (second_component_preserves_property h m).2]
      exact (a'.p_lifts_to_ring _ _ (second_component_preserves_property h m).1).1.1) fun t w =>
    let ⟨G, m, k⟩ := b.orbit_set_decomposition v s (l w); ⟨_, ⟨G, ⟨t, m, k⟩, rfl⟩, subset_of_saturation _ _ ⟨m.1, m.2.2⟩⟩
  obtain ⟨β, i, r, w, rfl⟩ := z u
  have j := (g _).2 ⟨1, one_mem _, β, i, rfl⟩
  obtain ⟨G', c, d⟩ := exists_image_cover v.lv (b.g1 j) m.2.1
  have o : ∀ r, vec_concat e x r ∈ h_omega_set E.L E.y₀ G → vec_concat e x (multiplicative_action_instance β r) ∈ h_omega_set E.L E.y₀ G' := fun r w =>
    d.le ⟨_, w, by rw [action_pair_decompose, gl_rep_one]⟩
  have m' : E.good_sequence_properties G' (vec_concat e x (multiplicative_action_instance β r)) := ⟨(o r w).1, c, (o r w).2⟩
  refine ⟨G', m', by rw [k, ← (membership_gives_decomposition m').2, ← d, orbit_closure_translation_invariant j, (membership_gives_decomposition m).2], z.trans ?_⟩
  rw [← (second_component_preserves_property h m').2, ← (membership_gives_decomposition m').2]
  exact (orbit_closure_translation_invariant i _).ge.trans (orbit_map_monotone fun _ ⟨r, w, k⟩ => k ▸ o r w)
include a
theorem filter_product_combination (z : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X 𝓕 Z) (w : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D'.X 𝓕' V) : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation E.X 𝓖 (pair_set_bounded_dependence_structure e Z V) := by
  obtain ⟨c, d⟩ := separation_iff_pointwise.1 ((a.cl Z).1 z).1
  obtain ⟨c', d'⟩ := separation_iff_pointwise.1 ((a'.cl V).1 w).1
  refine (b.cl _).2 ⟨separation_iff_pointwise.2 ⟨fun _ ⟨x, s, y, t, k⟩ => k ▸ (product_domain_iff h x y).2 ⟨c s, c' t⟩, fun p t n => ?_⟩,
    closure_eq_invariant_set.2 fun γ m _ ⟨x, s, y, t, k⟩ => ?_⟩
  · obtain ⟨x, y, rfl⟩ := sumElimReindex_surjective e p
    rcases not_and_or.1 (mt mem_pair_set_iff.2 n) with n | n
    · obtain ⟨f, f1, f2, l_fixes_vector_c⟩ := d x ((product_domain_iff h x y).1 t).1 n
      exact ⟨_, left_inclusion_preserves_class h v.ch f1, by rwa [sumElimReindex_inl_recovers_x], fun _ ⟨r, s, _, _, k⟩ => by rw [k, sumElimReindex_inl_recovers_x]; exact l_fixes_vector_c r s⟩
    · obtain ⟨f, f1, f2, l_fixes_vector_c⟩ := d' y ((product_domain_iff h x y).1 t).2 n
      exact ⟨_, right_inclusion_preserves_class h v.ch f1, by rwa [sumElimReindex_inr_recovers_xprime], fun _ ⟨_, _, r, s, k⟩ => by rw [k, sumElimReindex_inr_recovers_xprime]; exact l_fixes_vector_c r s⟩
  · obtain ⟨α, i, β, j, rfl⟩ := (g γ).1 m
    exact ⟨_, a.action_preserves_membership z i s, _, a'.action_preserves_membership w j t, k ▸ action_pair_decompose _ _ _ _⟩

end almost_complex_lattice_automorphic.auxiliary_structure_parametric_polynomial_construction_3
