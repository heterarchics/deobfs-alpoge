import Proofs.matrix_congruence_admissible
import Proofs.commutator_pigeonhole
import Proofs.unit_separated_ring

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A
open Matrix data_bundle_almost_complex_lattice_automorphic K
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound multiplicative_submultiplicative has_good_index refined_local_solution_data)
section
variable {n l m : ℕ} {H : frobenius_lift_framework.graded_structure n l} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
theorem map_preserves_group_membership {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} (h2 : IsUnit (2 : A)) (φ : A →+* B) {g : sq_matrix n A} (h : g ∈ algebraic_group_decomposition.G H Λ ⊤) : g.map φ ∈ algebraic_group_decomposition.G H Λ ⊤ :=
  (sup_le (algebraic_group_decomposition.t_upper_bound fun ν u _ _ => Submonoid.mem_comap.2 ((algebraic_group_decomposition.phi_map_matrix_commutes φ ν u).symm ▸ algebraic_group_decomposition.torus_in_group_G (algebraic_group_decomposition.unit_action_in_T ν trivial trivial)))
    (algebraic_group_decomposition.upper_monotone_in_level fun i a b x _ => Submonoid.mem_comap.2 ((algebraic_group_decomposition.map_x_component φ h2 i x).symm ▸ algebraic_group_decomposition.root_elem_in_group_G a b trivial)) :
      algebraic_group_decomposition.G H Λ ⊤ ≤ (algebraic_group_decomposition.G H Λ ⊤).comap φ.mapMatrix) h
theorem ideal_relation_map {a : matrix_inverse_data n m R} (f : A →+* B) {π : A} {x x' : R →+* A} {Y} (h : weight_decomposition_data H a (Ideal.span {π}) x x' Y) :
    weight_decomposition_data H a (Ideal.span {f π}) (f.comp x) (f.comp x') (Y.map f) := by
  obtain ⟨u, q, v, w⟩ := h
  have l : Ideal.span {π} ≤ (Ideal.span {f π}).comap f := (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton_self _)
  refine ⟨fun g => by simpa only [Ideal.mem_comap, map_sub, RingHom.comp_apply] using l (u g), f ∘ q, fun J => by
    simpa only [map_nsmul, map_prod, map_pow, map_sub, RingHom.comp_apply, Function.comp_apply] using congrArg f (v J), fun k => (w k).mono fun N t i j => ?_⟩
  simpa only [Ideal.mem_comap, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_sum, map_mul,
    map_apply, RingHom.comp_apply, Function.comp_apply] using
    ((Ideal.pow_right_mono l k).trans (Ideal.le_comap_pow f k)) (t i j)
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D C p} {P Q P' Q' : triplet_structure e} {y y' : vec_2 D.n ℝ}
  {a u η : sq_matrix D.n (contraction_like_map p)} {c : refined_local_solution_data e.w C e.s 3} {h : sq_matrix e.s.N ℂ} {τ τ₂ : ℂ ≃+* ℂ} {τ' τ₂' : e.w.V →+* e.w.V}
variable (P P' τ τ') in
def main_hypothesis_structure_hypothesis_chains_and_bounded_existence : Prop := ∃ c ∈ e.𝒜 3, ∃ x y a E y' u E', ∃ h : sq_matrix e.s.N ℂ, Eq P ⟨y, a, h * E⟩ ∧ a ∈ transfer_structure_congruence D p ∧ c.is_pull_family x y E ∧ is_admissible_triple_idempotent_eigenvalue_bounds C y y' u τ ∧
  c.is_pull_family (τ'.comp x) y' E' ∧ Eq ⟨y', u * a, h.map τ * E'⟩ P'
theorem conjugation_map_apply (s : compatible_data τ P P') (t : Eq P' Q') : compatible_data τ P Q' :=
  let ⟨c, x, x', h, u, v, w, y', k, k', E, m, l, r⟩ := s; ⟨c, x, x', h, u, unique_representation_of_bounded_integer_structure v t, w, y', k, k', E, m, l, eq_trans_idempotent_eigenvalue_bounds r t⟩
theorem equivariant_scaling {x} (u : shift_le_x P c x h) (g) : shift_le_x (P.apply_group_element_at_index g) c x (g.map e.K.subtype * h) :=
  let ⟨_, _, _, w, k, o⟩ := relation_backward_direction u; relation_forward_direction u.1 (by rw [Matrix.mul_assoc]; exact eq_field_map_congruence w g) k o
theorem relation_preserved_under_field_automorphism (s : compatible_data τ P P') (ψ : e.K ≃+* e.K) (co : ∀ a, (ψ a : ℂ) = τ a) (g) : compatible_data τ (P.apply_group_element_at_index g) (P'.apply_group_element_at_index (g.map ψ)) := by
  obtain ⟨c, x, x', h, u, v, w, y', k, k', E, m, l, r⟩ := s
  refine ⟨c, x, x', _, equivariant_scaling u g, ?_, w, y', k, k', _, m, l, eq_field_map_congruence r _⟩
  rw [Matrix.map_mul, show (g.map e.K.subtype).map τ = (g.map ψ).map e.K.subtype from Matrix.ext fun i j => (co _).symm]
  exact equivariant_scaling v _
variable (h3 : 3 < p) (fn : homomorphism_compatibility) (G : hypothesis_structure_nonzero_weights e τ τ')
include h3 fn G
theorem relation_transfer_across_equivalence (s : compatible_data τ P P') (t : good_homomorphism_data P.y P.a y a) (m : is_admissible_triple_idempotent_eigenvalue_bounds C y y' u τ) : good_homomorphism_data P'.y P'.a y' (u * a) :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, k, l, r⟩ := s; (eq_component_extraction r).symm.trans (admissible_pair_relation h3 fn t (G.admissible_from_relation h3 k l) m)
theorem equivalence_respects_equality (s : main_hypothesis_structure_hypothesis_chains_and_bounded_existence P P' τ τ') (s' : main_hypothesis_structure_hypothesis_chains_and_bounded_existence Q Q' τ τ') (t : Eq P Q) : Eq P' Q' := by
  obtain ⟨c, m, x, y, a, E, y', u, E', h, w, -, o, r, o', v⟩ := s
  obtain ⟨c₁, m₁, x₁, y₁, a₁, E₁, tensor_compat_var, u₁, E₁', h₁, w₁, -, o₁, r₁, h_height_bound_17, v₁⟩ := s'
  obtain ⟨d, cd, α, hk, (rfl : y₁ = transpose_2 α y), (rfl : a₁ = semiconj_map p α * a), f⟩ := eq_trans_idempotent_eigenvalue_bounds (eq_symm_idempotent_eigenvalue_bounds w) (eq_trans_idempotent_eigenvalue_bounds t w₁)
  obtain ⟨k, -, -, j⟩ := coprime_over_relation h3 m m₁ cd hk o o₁
  obtain rfl : h = h₁ * k.map e.w.V.subtype :=
    matrix_congruence_left_cancellation o (f.symm.trans ((Matrix.mul_assoc _ _ _).trans (by rw [j, Matrix.mul_assoc])))
  obtain ⟨β, hk', rfl, q⟩ := admissible_beta_existence h3 fn hk r r₁
  refine eq_trans_idempotent_eigenvalue_bounds (eq_symm_idempotent_eigenvalue_bounds v) (eq_trans_idempotent_eigenvalue_bounds ⟨d, cd, β, hk', rfl, ?_, ?_⟩ v₁)
  · change u₁ * _ = _ * (u * a)
    rw [← mul_assoc, ← q, mul_assoc]
  · change _ * E₁' * _ = _ * E'
    rw [Matrix.mul_assoc, G.sg c m c₁ m₁ d α β x x₁ y y' u u₁ E E₁ E' E₁' _ hk o o₁ r r₁ q o' h_height_bound_17 j, Matrix.map_mul, Matrix.mul_assoc]
theorem equivalence_implies_relation (s : compatible_data τ P P') : main_hypothesis_structure_hypothesis_chains_and_bounded_existence P P' τ τ' := by
  obtain ⟨c, x, x', h, u, v, w, -⟩ := id s
  obtain rfl : x' = τ'.comp x := RingHom.ext fun f => Subtype.ext ((w f).trans (G.co _).symm)
  obtain ⟨y, a, E, t, k, o⟩ := relation_backward_direction u
  obtain ⟨z, b, F, t', k', o'⟩ := relation_backward_direction v
  obtain ⟨y', j, r⟩ := G.ex (convergence_implies_membership_idempotent_eigenvalue_bounds (convergence_from o))
  obtain ⟨γ, g, (rfl : z = _), (rfl : b = _)⟩ := ((relation_transfer_across_equivalence h3 fn G s (eq_component_extraction t) r).symm.trans (eq_component_extraction t')).tag_of h3 (modular_set_mul_closed r.1 k) k'
  exact ⟨c, u.1, x, y, a, E, y', j, _, h, t, k.1, o, r, congruence_group_action_mul g o', eq_trans_idempotent_eigenvalue_bounds (eq_from_gamma_data g rfl rfl (Matrix.mul_assoc _ _ _)) (eq_symm_idempotent_eigenvalue_bounds t')⟩
theorem exists_equivariant_conjugate {x} (u : shift_le_x P c x h) : ∃ P', compatible_data τ P P' ∧ shift_le_x P' c (τ'.comp x) (h.map τ) := by
  obtain ⟨y, a, E, t, k, o⟩ := relation_backward_direction u
  obtain ⟨y', j, r⟩ := G.ex (convergence_implies_membership_idempotent_eigenvalue_bounds (convergence_from o))
  obtain ⟨E', o'⟩ := G.on u.1 o r
  obtain ⟨z, i, r'⟩ := G.ex (convergence_implies_membership_idempotent_eigenvalue_bounds u.2.1.1)
  obtain ⟨F, s⟩ := eq_exists_left (P := ⟨y', j * a, h.map τ * E'⟩) (admissible_pair_relation h3 fn (eq_component_extraction t) r' r)
  obtain ⟨-, w, m, l⟩ := r'
  have v := relation_forward_direction (h := h.map τ) u.1 eq_refl_idempotent_eigenvalue_bounds (modular_set_mul_closed r.1 k) o'
  exact ⟨_, ⟨c, x, _, h, u, v, fun f => G.co _, z, w, i, F, m, l, s⟩, v⟩
theorem eq_respects_isomorphism (s : compatible_data τ P P') (s' : compatible_data τ Q Q') (t : Eq P Q) : Eq P' Q' := equivalence_respects_equality h3 fn G (equivalence_implies_relation h3 fn G s) (equivalence_implies_relation h3 fn G s') t
theorem conjugate_closed_under_equiv {x} (s : compatible_data τ P P') (u : shift_le_x P c x h) : shift_le_x P' c (τ'.comp x) (h.map τ) :=
  let ⟨_, r, v⟩ := exists_equivariant_conjugate h3 fn G u; unique_representation_of_bounded_integer_structure v (eq_respects_isomorphism h3 fn G r s eq_refl_idempotent_eigenvalue_bounds)
theorem equiv_respects_evaluation (n : height_bound_monomial_system D p) (s : compatible_data τ P P') (g : η ∈ transfer_structure_congruence D p) : compatible_data τ (P.mul_preservation η) (P'.mul_preservation η) := by
  obtain ⟨c, m, x, y, a, E, y', u, E', h, w, k, o, r, o', v⟩ := equivalence_implies_relation h3 fn G s
  obtain ⟨_, _, _, t⟩ := existence_of_valid_Q_relation_factorization_and_transfer_2 h3 n m (eq_respects_sieve_and_relation_foundation w η) (target_set_mul_closed k g) o
  obtain ⟨_, s', -⟩ := exists_equivariant_conjugate h3 fn G t
  exact conjugation_map_apply s' (equivalence_respects_equality h3 fn G (equivalence_implies_relation h3 fn G s') ⟨c, m, x, y, a * η, E, y', u, E', h, eq_respects_sieve_and_relation_foundation w η, target_set_mul_closed k g, o, r, o',
    by rw [← mul_assoc]; exact eq_respects_sieve_and_relation_foundation v η⟩ eq_refl_idempotent_eigenvalue_bounds)
theorem relation_preserved_under_equiv (s : compatible_data τ P P') (s' : compatible_data τ Q Q') (t : approximable_by_witness P Q) : approximable_by_witness P' Q' := by
  obtain ⟨P₁, Q₁, w, w', k, t⟩ := t
  obtain ⟨_, _, _, _, u, -⟩ := id s
  obtain ⟨_, _, _, _, u', -⟩ := id s'
  obtain ⟨y', i, r⟩ := G.ex (convergence_implies_membership_idempotent_eigenvalue_bounds (eq_preserves w u.2.1).1)
  obtain ⟨z', j, r'⟩ := G.ex (convergence_implies_membership_idempotent_eigenvalue_bounds (eq_preserves w' u'.2.1).1)
  refine equiv_transfer (relation_transfer_across_equivalence h3 fn G s (eq_component_extraction w) r) (relation_transfer_across_equivalence h3 fn G s' (eq_component_extraction w') r') (modular_set_mul_closed r.1 k) fun M m c => ?_
  obtain ⟨γ, g, sp, cg⟩ := t M m c
  obtain ⟨z, v, r₁, q⟩ := G.linear_combination_of_evaluations h3 m c r' (convergence_implies_membership_idempotent_eigenvalue_bounds (approximation_implies_convergence sp))
  have h_orthogonal_levels_3 := modular_set_mul_closed (unit_in_level_set h3 (gamma_construction_in_special_set g)) k
  obtain ⟨γ', g', rfl, f⟩ := (admissible_pair_relation h3 fn ⟨1, _, Nat.coprime_one_left p, unit_for g, (hom_group_action_equiv _ _).symm, rfl⟩ r r₁).tag_of h3 (modular_set_mul_closed r.1 k)
    (modular_set_mul_closed r₁.1 h_orthogonal_levels_3)
  exact ⟨γ', g', G.sp M m c _ _ _ _ v j r₁ r' q sp, f ▸ relation_M_transitive (rel_mul_right (fun _ => modular_set_implies_condition h_orthogonal_levels_3) q) (rel_mul_left (fun _ => modular_set_implies_condition r'.1) cg)⟩
theorem relation2_preserved_under_equiv (s : compatible_data τ P P') (s' : compatible_data τ Q Q') (t : approx_pair_polynomial_approximation_bounds_2 P Q) : approx_pair_polynomial_approximation_bounds_2 P' Q' := by
  obtain ⟨r, c, x, x', h, φ, π, Y, u, v, w, t⟩ := t
  refine ⟨relation_preserved_under_equiv h3 fn G s s' r, c, _, _, _, φ, τ' π, Y.map τ', ?_, conjugate_closed_under_equiv h3 fn G s' v, by rwa [G.co, G.nu], ideal_relation_map τ' t⟩
  rw [show (Y.map τ').map e.w.V.subtype = (Y.map e.w.V.subtype).map τ from Matrix.ext fun i j => G.co _, ← Matrix.map_mul]
  exact conjugate_closed_under_equiv h3 fn G s u
theorem equiv_trans_composition (G' : hypothesis_structure_nonzero_weights e τ₂ τ₂') (s : compatible_data τ P P') (s' : compatible_data τ₂ P' Q') : compatible_data (τ.trans τ₂) P Q' := by
  obtain ⟨c, x, x', h, u, v, w, y', k, k', E, m, l, r⟩ := s
  have t := G.admissible_from_relation h3 m l
  obtain ⟨z, j, t'⟩ := G'.ex t.X.2
  obtain ⟨F, f⟩ := eq_exists_left (relation_transfer_across_equivalence h3 fn G' s' (eq_component_extraction r).symm t').symm
  obtain ⟨-, k₂, m₂, l₂⟩ := t.mul t'
  exact ⟨c, x, _, h, u, conjugate_closed_under_equiv h3 fn G' s' v, fun f => (G'.co _).trans (congrArg τ₂ (w f)), z, k₂, _, F, m₂, l₂, by
    rw [mul_assoc]; exact f⟩
theorem equiv_under_field_automorphism (s : compatible_data τ P P') (ψ : e.K ≃+* e.K) (co : ∀ a, (ψ a : ℂ) = τ a) (cm : ∀ a, ψ (e.σ a) = e.σ (ψ a)) {h b} (t : structure_special_element_closure_congruence P h b) :
    structure_special_element_closure_congruence P' (h.map ψ) (b.map ψ) := by
  obtain ⟨g, c, x, u, φ, _, l, ⟨Y, t, rfl⟩, f⟩ := t
  let χ : e.W →+* e.W := (ψ.toRingHom.comp e.W.subtype).codRestrict e.W fun a =>
    (e.valuation_power_set_bound _).2 (((congrArg e.v.ν (co a)).trans (G.nu _)).trans_le ((e.valuation_power_set_bound _).1 a.2))
  have t' := ideal_relation_map χ t
  rw [map_natCast, show χ.comp (e.sigma_on_W.comp x) = e.sigma_on_W.comp (χ.comp x) from RingHom.ext fun r => Subtype.ext (cm _)] at t'
  refine ⟨map_preserves_group_membership two_ne_zero.isUnit ψ.toRingHom g, c, χ.comp x, ?_, φ, _, l, ⟨_, t', Matrix.map_mul (f := χ)⟩, ?_⟩
  · rw [show e.ι.comp (χ.comp x) = τ'.comp (e.ι.comp x) from RingHom.ext fun r => Subtype.ext ((co _).trans (G.co (e.ι (x r))).symm),
      show (h.map ψ).map e.K.subtype = (h.map e.K.subtype).map τ from Matrix.ext fun i j => co _]
    exact conjugate_closed_under_equiv h3 fn G s u
  have := congrArg (Matrix.map · ψ) f
  simp only [Matrix.map_mul (f := ψ)] at this
  rw [show (h.map ψ).map e.σ = (h.map e.σ).map ψ from Matrix.ext fun i j => (cm _).symm]
  exact this.trans (Matrix.ext fun i j => (map_mul ψ _ _).trans (congrArg (· * _) (map_natCast ψ p)))
omit h3 fn G
theorem property_one_from_group_and_function (grp : ring_structure_axiom) (fn : homomorphism_compatibility) : equivariant_polynomial_functor_property := fun D C g ite_choice => by
  obtain ⟨c1, -, grp⟩ := grp D C g ite_choice
  refine ⟨c1 + 3, by omega, fun p _ e he hc f P => ?_⟩
  obtain ⟨-, G2, ad_cubed_eq_ad, form_preservation_diophantine, -⟩ := grp p e he (by omega)
  have h3 : 3 < p := by omega
  obtain ⟨⟨_, G'⟩, G⟩ := sigma_iterate_existence h3 fn form_preservation_diophantine
  obtain ⟨τ', G⟩ := G f
  have co : ∀ (f : ℕ) a, ((e.σ ^ f : e.K ≃+* e.K) a : ℂ) = (e.v.σ ^ f : ℂ ≃+* ℂ) a := fun f a => by
    induction f with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ f ih => rw [pow_succ', pow_succ']; exact (e.hK.1 _).trans (congrArg e.v.σ ih)
  exact ⟨fun c x h u => (exists_equivariant_conjugate h3 fn G u).imp fun _ t => t.1, fun P' s => ⟨fun Q Q' s' =>
    ⟨eq_respects_isomorphism h3 fn G s s', relation_preserved_under_equiv h3 fn G s s', relation2_preserved_under_equiv h3 fn G s s'⟩, fun η g => equiv_respects_evaluation h3 fn G (lifting_property_sufficient_condition ad_cubed_eq_ad) s (G2 g),
    relation_preserved_under_field_automorphism s _ (co f), fun P'' s' => by rw [pow_succ']; exact equiv_trans_composition h3 fn G G' s s', fun h b => equiv_under_field_automorphism h3 fn G s _ (co f) fun a =>
      RingEquiv.congr_fun ((pow_succ e.σ f).symm.trans (pow_succ' e.σ f)) a⟩⟩
theorem monomial_sum_is_homogeneous (grp : ring_structure_axiom) (fn : homomorphism_compatibility) : refinement_property := fun D C g ite_choice =>
  let ⟨c, _, grp⟩ := grp D C g ite_choice
  ⟨c + 3, by omega, fun p _ e he hc f => let ⟨_, G⟩ := (sigma_iterate_existence (by omega) fn (grp p e he (by omega)).2.2.2.1).2 f; G.preserves_mem⟩

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A
