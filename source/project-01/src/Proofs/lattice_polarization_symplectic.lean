import Proofs.abelian_variety_heights_2
import Proofs.hermitian_imag_part
import Proofs.theta_nonzero_density
import Proofs.theta_function_lattice_bounds
set_option autoImplicit false

open galois_stabilizer_arithmetic group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure Matrix
namespace theta_abelian_variety_heights.P.spanning_communicator_condition
variable {g : ℕ}

theorem linear_form_shift {a : V (Fin g)} (h : a ∈ fiber_structure g) : ∃ l, lattice_span l = a := by
  induction h using AddSubgroup.closure_induction with
  | mem _ h => exact h
  | zero => exact ⟨0, by ext <;> simp [lattice_span]⟩
  | add _ _ _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨l', rfl⟩ := b
    exact ⟨l + l', by ext <;> simp [lattice_span]⟩
  | neg _ _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [lattice_span]⟩

theorem int {a b : V (Fin g)} (h : a ∈ fiber_structure g) (k : b ∈ fiber_structure g) : ∃ n : ℤ, sym a b = n := by
  obtain ⟨l, rfl⟩ := linear_form_shift h
  obtain ⟨l', rfl⟩ := linear_form_shift k
  exact ⟨l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1, by simp [sym, lattice_span, dotProduct]⟩

theorem ratio_in_field {b : V (Fin g)} {n : ℕ} (z : n ≠ 0) (h : n • b ∈ fiber_structure g) : ∃ a, vanishing_ideal_cone_geometry.replace_form a = b := by
  obtain ⟨l, e⟩ := linear_form_shift h
  have z' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine ⟨(fun i => l.1 i / n, fun i => l.2 i / n), Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · have : (l.1 i : ℝ) = n • b.1 i := congrFun (congrArg Prod.fst e) i
    simp [vanishing_ideal_cone_geometry.replace_form, this, z']
  · have : (l.2 i : ℝ) = n • b.2 i := congrFun (congrArg Prod.snd e) i
    simp [vanishing_ideal_cone_geometry.replace_form, this, z']

theorem Q_to_B {a : V (Fin g)} (h : ∀ b, sym a b = 0) : a = 0 :=
  Prod.ext (dotProduct_self_eq_zero.1 (by simpa [sym] using h (0, a.1))) (dotProduct_self_eq_zero.1 (by simpa [sym] using h (a.2, 0)))

end theta_abelian_variety_heights.P.spanning_communicator_condition

open theta_abelian_variety_heights theta_abelian_variety_heights.P.spanning_communicator_condition in
theorem theta_abelian_variety_heights.P.product_powers (polarization_existence_assertion : theta_abelian_variety_heights.polarization_existence_theta_abelian_variety_heights) (sc_iterate_predicate : theta_abelian_variety_heights.abelian_variety_realization) (property_holds : theta_abelian_variety_heights.hermitian_form_existence) (alg : theta_abelian_variety_heights.master_axioms) (sum_of_well_defined_families : theta_abelian_variety_heights.height_subadditivity_theta_abelian_variety_heights) (matrix_factorization_consequence : theta_abelian_variety_heights.transcendence_basis_extension_main) : theta_abelian_variety_heights.height_bound_period := by
  intro K _ A m c s T _ x τ ρ p ψ _ f C ind ⟨N, hN, sum_is_type_fn⟩ P
  obtain ⟨H, ϑ, fin_measurable, hs, ne, val, inj, -⟩ := s.emb.coefficient_true_branch
  have b_prime_anticommutes_with_a := s.emb.base
  have coeff_map_sum : ∀ {h : ℕ} {Ω : Matrix (Fin h) (Fin h) ℂ}, symmetric_positive_definite_imaginary Ω → Function.Surjective (affine_transform Ω) := fun q => q.lift_equiv_from_images.elim fun E e => e ▸ E.surjective
  have inv_fun_decode : ∀ {h : ℕ} {Ω : Matrix (Fin h) (Fin h) ℂ} {N : Matrix (Fin h) (Fin A.dim) ℂ} {ϑ : (Fin A.dim → ℂ) → extended_index_type_sieve_bilinear_intersection_axioms (Fin h) 4 → ℂ}, symmetric_positive_definite_imaginary Ω →
      (∀ z b, affine_transform Ω b = N *ᵥ z → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ z = κ • to_int_finsupp 4 Ω b) → ∀ z, ϑ z ≠ 0 := fun q v z => by
    obtain ⟨b, r⟩ := coeff_map_sum q _
    obtain ⟨κ, k, t⟩ := v z b r
    rw [t]
    exact smul_ne_zero k (q.vector_x_one_ne_zero ⟨2, rfl⟩ (by norm_num) b)
  obtain ⟨E, hE⟩ := s.emb.tr.sg.lift_equiv_from_images
  have perm_cond_apply : ∀ z, affine_transform s.X.Ω (E.symm z) = z := fun z => (congrFun hE _).symm.trans (E.apply_symm_apply z)
  have hb : ∀ l ∈ s.Λ, ∃ b ∈ fiber_structure _, affine_transform s.W b = N *ᵥ l := fun l m => (coeff_map_sum s.ex_mem_degree_sum.sg (N *ᵥ l)).imp fun b q =>
    ⟨(QuotientAddGroup.eq_zero_iff b).1 ((ind N hN l 0 b ((b_prime_anticommutes_with_a.ker.1 l).2 m) q).symm.trans (by rw [map_zero, map_zero])), q⟩
  obtain ⟨H', threshold_val, h_prime_exists_2, hs', v'⟩ := property_holds _ _ s.Λ s.W N s.ex_mem_degree_sum.sg hb
  have hz : ∀ z w, (star w ⬝ᵥ H *ᵥ z).im = sym (E.symm z) (E.symm w) := fun z w => by rw [← hs, perm_cond_apply, perm_cond_apply, subfield_bounded_by_D_w]
  obtain ⟨Ω, N', n, sg, dt, n0, nat_index_eq, pair_two_eq_add, h2⟩ := polarization_existence_assertion _ s.Λ ((16 * C + 1) • H - H') b_prime_anticommutes_with_a.lattice_span (pderiv_lift_coeff (16 * C) (fin_measurable.to_nat_primrec b_prime_anticommutes_with_a.lattice_span fun e => ne 0 (congrFun e 0)).1 (fun z q =>
      E.symm.map_eq_zero_iff.1 (Q_to_B fun b => by rw [← E.symm_apply_apply b, ← hz, q, dotProduct_zero, Complex.zero_im])) h_prime_exists_2.star_self_adjoint_expression fun z => by
      obtain ⟨b, r⟩ := coeff_map_sum s.ex_mem_degree_sum.sg (N *ᵥ z)
      obtain ⟨b', r'⟩ := coeff_map_sum s.ex_mem_degree_sum.sg (N *ᵥ (Complex.I • z))
      have t := sum_is_type_fn (E.symm z) (E.symm (Complex.I • z)) b b' (by rw [perm_cond_apply, perm_cond_apply]) (by rw [perm_cond_apply, r]) (by rw [perm_cond_apply, r'])
      refine (hs' _ _ _ _ r' r).trans_le ?_
      rw [hz]
      push_cast
      linarith) fun l q l' q' => by
    obtain ⟨b, o, r⟩ := hb l q
    obtain ⟨b', o', r'⟩ := hb l' q'
    obtain ⟨i, e⟩ := int o o'
    obtain ⟨i', e'⟩ := int (s.emb.tr.ker.1 ((s.emb.subring_of_pairs.1 (E.symm l)).1 ((perm_cond_apply l).symm ▸ q))) (s.emb.tr.ker.1 ((s.emb.subring_of_pairs.1 (E.symm l')).1 ((perm_cond_apply l').symm ▸ q')))
    have t := hs' _ _ _ _ r r'
    rw [subfield_bounded_by_D_w] at t
    refine ⟨(16 * C + 1) * i' - 16 * i, ?_⟩
    rw [subfield_bounded_by_D_w, (linear_map_preserves_reduction _ _ _ _ _).2, t, hz, e, e']
    push_cast
    ring
  obtain ⟨E', h_k_exists_2⟩ := sg.lift_equiv_from_images
  obtain ⟨j, hj⟩ : ∃ j : V (Fin A.dim) →+ low_rank_decomposition_circuit_complexity_encoding_3 (to_algebra_object A) s.e, ∀ a, j a = s.j (E.symm (N' *ᵥ affine_transform Ω a)) :=
    ⟨AddMonoidHom.mk' (fun a => s.j (E.symm (N' *ᵥ affine_transform Ω a))) fun a b => by rw [← h_k_exists_2, map_add, mulVec_add, map_add, map_add], fun _ => rfl⟩
  have ring_int_embedding : ∀ a, j a = 0 ↔ N' *ᵥ affine_transform Ω a ∈ s.Λ := fun a => by rw [hj, ← s.emb.subring_of_pairs.1, perm_cond_apply]
  obtain ⟨U, t, w, N₀, ex, d₀, h₀⟩ := s.emb.tr.exp
  obtain ⟨M, _, X, π, e, -⟩ := sc_iterate_predicate K (to_algebra_object A) s.e s.ε _ Ω j s.ex_mem_degree_sum.ex ⟨s.emb.tr.dim, sg, ⟨fun a h => nat_index_eq a ((ring_int_embedding a).1 h), n, n0, fun l h => (ring_int_embedding _).2 (pair_two_eq_add l h)⟩,
    U, t, w, N₀ * N', ex, (det_mul N₀ N').trans_ne (mul_ne_zero d₀ dt), fun a => by rw [hj, h₀, perm_cond_apply, mulVec_mulVec]⟩
  obtain ⟨-, T', _, x', τ', ρ', p'⟩ := matrix_factorization_consequence _ s.e Ω X.c s.ε X.θ (e ▸ X.ex_mem_degree_sum)
  have term_inv : ∀ z, N' *ᵥ (N'⁻¹ *ᵥ z) = z := fun z => by rw [mulVec_mulVec, mul_nonsing_inv _ dt.isUnit, one_mulVec]
  obtain ⟨H₂, h_s2_exists, h_property_holds, hs₂, v₂⟩ := property_holds _ _ s.Λ Ω N'⁻¹ sg fun l m => (coeff_map_sum sg _).imp fun b q => ⟨nat_index_eq b (by rwa [q, term_inv]), q⟩
  have al := alg _ _ s.e s.Λ s.u b_prime_anticommutes_with_a _ _ H H₂ ϑ h_s2_exists s.y fin_measurable h_property_holds (fun z => ⟨ne z, inv_fun_decode sg v₂ z⟩) val inj fun z i i0 q => by
    obtain ⟨b, r⟩ := coeff_map_sum sg (N'⁻¹ *ᵥ z)
    obtain ⟨κ, -, k⟩ := v₂ z b r
    obtain ⟨a, rfl⟩ := ratio_in_field (b := b) i0 (nat_index_eq _ (by rwa [← h_k_exists_2, map_nsmul, h_k_exists_2, r, mulVec_smul, term_inv]))
    obtain ⟨c', k'⟩ := p'.val _ _ (p'.tor a)
    exact ⟨κ * c', x' (τ' a), by rw [k, k', smul_smul]⟩
  choose z hz' using b_prime_anticommutes_with_a.mvpoly_eq_sum_monomials_from_support
  choose c' y hy using fun a => al _ a (hz' a)
  have q := sum_of_well_defined_families _ _ s.e s.Λ s.u b_prime_anticommutes_with_a _ _ _ H' H₂ H (x ∘ f) y s.y 16 (16 * (16 * C + 1)) ⟨threshold_val, h_prime_exists_2, inv_fun_decode s.ex_mem_degree_sum.sg v', fun z a o => by
      obtain ⟨b, r⟩ := coeff_map_sum s.ex_mem_degree_sum.sg (N *ᵥ z)
      obtain ⟨κ, -, k⟩ := v' z b r
      obtain ⟨c', k'⟩ := p.val _ _ (ind N hN z a b o r)
      exact ⟨κ * c', by rw [k, k', smul_smul]; rfl⟩⟩ ⟨h_s2_exists, h_property_holds, inv_fun_decode sg v₂, fun w a o => by
      obtain ⟨χ, -, k⟩ := h_property_holds.affine_transform (w - z a) ((b_prime_anticommutes_with_a.ker.1 _).1 (by simpa using s.u.sub_mem o (hz' a)))
      have := k (z a)
      rw [add_sub_cancel, hy, smul_smul] at this
      exact ⟨_, this⟩⟩ ⟨ϑ, fin_measurable, ne, val⟩ (by
      have : H₂ = 16 • ((16 * C + 1) • H - H') := theta_abelian_variety_heights.P.spanning_communicator_condition.ext fun z w => by
        obtain ⟨b, r⟩ := coeff_map_sum sg (N'⁻¹ *ᵥ z)
        obtain ⟨b', r'⟩ := coeff_map_sum sg (N'⁻¹ *ᵥ w)
        refine (hs₂ _ _ _ _ r r').trans ?_
        rw [(linear_map_preserves_reduction _ _ 0 _ _).1, h2, r, r', term_inv, term_inv, subfield_bounded_by_D_w, Nat.cast_ofNat]
      rw [this, smul_sub, mul_smul, add_sub_cancel]) P
  have r : quadratic_limit_function (ht ∘ x ∘ f) P = quadratic_limit_function (ht ∘ x) (f P) := by simp only [quadratic_limit_function, Function.comp_apply, map_nsmul]
  rw [r] at q
  push_cast at q
  linarith
