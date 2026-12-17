import Proofs.admissible_ring_torsion

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence
open Matrix Module almost_complex_lattice_automorphic.L
variable {D : data_bundle_almost_complex_lattice_automorphic} (T : transfer_structure_transfer_structure_congruence D) {σ : ℂ ≃+* ℂ} {y y' x x' z z' : vec_2 D.n ℝ} {u u' : ℕ → sq_matrix D.n ℤ} {N : ℕ}

theorem commutativity_of_invertible_product {n : ℕ} {A B : sq_matrix n ℤ} (h : congruent_mod_n N (A * B) 1) : congruent_mod_n N (B * A) 1 := by
  rw [congruent_mod_N_iff_map_zmod, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h ⊢
  exact mul_eq_one_comm.1 h
theorem action_inv_right {n : ℕ} (γ : gl_int n) (y : vec_2 n ℝ) : multiplicative_action_instance γ⁻¹ (multiplicative_action_instance γ y) = y := by
  rw [multiplicative_action_instance, multiplicative_action_instance, mulVec_mulVec, (gl_int_to_matrix_R_inv γ).2, one_mulVec]
theorem set_antitone_in_M {M : ℕ} (d : N ∣ M) : D.tag_of M ≤ D.tag_of N := Subgroup.closure_mono fun _ h => ⟨h.1, approx_cong_of_dvd d h.2⟩
namespace transfer_structure_transfer_structure_congruence
theorem one' (h : y ∈ D.X) {γ : gl_int D.n} (g : γ ∈ D.tag_of 3) : T.is_Galois_equivariant_pair (.refl ℂ) y (multiplicative_action_instance γ y) fun _ => γ.1 :=
  (T.one y h _ _).2 ⟨γ, g, rfl, fun _ _ => congruent_mod_N_refl⟩
theorem ring_equiv_symm_solve (p : 0 < N) (e : congruent_mod_n N (u N * u' N) 1) (h : T.transfer_relation_at_N σ u N x x') : T.transfer_relation_at_N σ.symm u' N x' x := by
  obtain ⟨v, m, c⟩ := h
  obtain ⟨v', m', c'⟩ := T.inv _ _ _ _ m
  have a := approx_cong_mul (congruent_mod_N_refl (A := v' N)) (relation_M_transitive (approx_cong_mul c congruent_mod_N_refl) e)
  have b := approx_cong_mul (c' N p) (congruent_mod_N_refl (A := u' N))
  rw [← mul_assoc, mul_one] at a
  rw [one_mul] at b
  exact ⟨v', m', relation_M_transitive (relation_M_symmetric a) b⟩
theorem map_submodule_by_linear (m : T.is_Galois_equivariant_pair σ y y' u) {γ : gl_int D.n} (g : γ ∈ D.tag_of 3) (m' : T.is_Galois_equivariant_pair σ (multiplicative_action_instance γ y) z u') :
    ∃ β ∈ D.tag_of 3, z = multiplicative_action_instance β y' ∧ ∀ N, 0 < N → congruent_mod_n N (u' N * γ.1) (β.1 * u N) := by
  obtain ⟨v, i, c⟩ := T.inv _ _ _ _ m
  have a := T.mul _ _ _ _ _ _ _ i (T.mul _ _ _ _ _ _ _ (T.one' (T.wf _ _ _ _ m).1 g) m')
  rw [show σ.symm.trans ((RingEquiv.refl ℂ).trans σ) = .refl ℂ from σ.symm_trans_self] at a
  obtain ⟨β, b, e, f⟩ := (T.one _ (T.wf _ _ _ _ m).2.1 _ _).1 a
  refine ⟨β, b, e, fun N p => relation_M_transitive ?_ (approx_cong_mul (f N p) congruent_mod_N_refl)⟩
  have := approx_cong_mul (congruent_mod_N_refl (A := u' N * γ.1)) (c N p)
  rw [mul_one, ← mul_assoc] at this
  exact relation_M_symmetric this
theorem orbit_preservation_under_relation (p : 0 < N) (d : 3 ∣ N) (e : congruent_mod_n N (u N * u' N) 1) (h : T.transfer_relation_at_N σ u N x x') (h' : T.transfer_relation_at_N σ u N z z')
    (o : z ∈ jet_universe_contains_special_set (D.tag_of N) {x}) : z' ∈ jet_universe_contains_special_set (D.tag_of N) {x'} := by
  obtain ⟨γ, g, _, rfl, rfl⟩ := o
  obtain ⟨v, m, c⟩ := h
  obtain ⟨w, m', c'⟩ := h'
  obtain ⟨β, b, rfl, f⟩ := T.map_submodule_by_linear m (set_antitone_in_M d g) m'
  refine ⟨β, Subgroup.subset_closure ⟨(((field_property_instance D 3).1 β).1 b).1, ?_⟩, _, rfl, rfl⟩
  have a := approx_cong_mul (relation_M_transitive (relation_M_symmetric (relation_M_transitive (f N p) (approx_cong_mul congruent_mod_N_refl c))) (approx_cong_mul c' (((field_property_instance D N).1 γ).1 g).2))
    (congruent_mod_N_refl (A := u' N))
  have a' := approx_cong_mul (congruent_mod_N_refl (A := β.1)) e
  rw [mul_one, mul_assoc] at a
  rw [mul_one] at a'
  exact relation_M_transitive (relation_M_symmetric a') (relation_M_transitive a e)
end transfer_structure_transfer_structure_congruence

theorem zero_ring_subsingleton : galois_analytic_division_framework := fun D T σ y y' u m => by
  obtain ⟨u', m', c⟩ := T.inv _ _ _ _ m
  have w := T.wf _ _ _ _ m
  have w' := T.wf _ _ _ _ m'
  refine ⟨⟨u', ⟨fun N N' p d => ⟨w.2.2.2.1 N N' p d, w'.2.2.2.1 N N' p d⟩, fun N p a => ⟨(w.2.2.2.2 N p a).1, (w'.2.2.2.2 N p a).1⟩,
    fun N p => ⟨c N p, commutativity_of_invertible_product (c N p)⟩⟩, m', fun N p x x' => ⟨T.ring_equiv_symm_solve p (commutativity_of_invertible_product (c N p)), T.ring_equiv_symm_solve p (c N p)⟩⟩,
    fun γ g _ _ => T.map_submodule_by_linear m g, fun γ g => ⟨T.mul _ _ _ _ _ _ _ m (T.one' w.2.1 g), ?_⟩, fun M x x' p d h =>
      ⟨fun N e => ?_, fun z z' h' => ⟨T.orbit_preservation_under_relation p d (commutativity_of_invertible_product (c M p)) h h',
        T.orbit_preservation_under_relation p d (c M p) (T.ring_equiv_symm_solve p (commutativity_of_invertible_product (c M p)) h) (T.ring_equiv_symm_solve p (commutativity_of_invertible_product (c M p)) h')⟩⟩⟩
  · have := T.one' (T.wf _ _ _ _ (T.one' w.1 g)).2.1 (inv_mem g)
    rw [action_inv_right] at this
    exact T.mul _ _ _ _ _ _ _ this m
  · obtain ⟨v, a, b⟩ := h
    exact ⟨v, a, relation_M_transitive ((T.wf _ _ _ _ a).2.2.2.1 N M p e) (relation_M_transitive (approx_cong_of_dvd e b) (relation_M_symmetric (w.2.2.2.1 N M p e)))⟩

end almost_complex_lattice_automorphic.transfer_structure_congruence
