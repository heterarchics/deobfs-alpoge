import Proofs.quotient_module_bilinear_form
import Proofs.block_diag_quadratic_forms

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix

variable {g n : ℕ} {σ τ : RingAut ℂ} {u v : AddMonoid.End (quotient_module_type g)} {F G H : V (Fin g) → ℂ}
  {a a' a'' : pair_of_rational_vectors (Fin g)}

private theorem row_op_closed_property.right (h : row_op_closed_property (v * u) n a a'') (k : row_op_closed_property u n a a') : row_op_closed_property v n a' a'' :=
  (congrArg v k).symm.trans h

private theorem row_op_closed_property.inverse_symm (h : row_op_closed_property v n a a') (one : u * v = 1) : row_op_closed_property u n a' a :=
  row_op_closed_property.right (one ▸ rfl) h

private theorem perm_preserves_agreement_sets.mul (h : perm_preserves_agreement_sets τ v G H) (k : perm_preserves_agreement_sets σ u F G) : perm_preserves_agreement_sets (τ * σ) (v * u) F H := by
  intro n n₀ a a'' ha p
  obtain ⟨a', q⟩ := endomorphism_relation_total u (mul_ne_zero two_ne_zero n₀) a
  rw [RingAut.mul_apply, k n n₀ a a' ha q, h n n₀ a' a'' (q.related_element_preserves_submodule_membership (by positivity) ha) (p.right q)]

private theorem perm_preserves_agreement_sets.inv_2 (h : perm_preserves_agreement_sets σ u F G) (one : u * v = 1) : perm_preserves_agreement_sets σ⁻¹ v G F := fun n n₀ a a' ha p => by
  rw [← h n n₀ a' a (p.related_element_preserves_submodule_membership (by positivity) ha) (p.inverse_symm one)]
  exact σ.symm_apply_apply _

private theorem bilinear_form_automorphism_compatibility.mul (h : bilinear_form_automorphism_compatibility τ v) (k : bilinear_form_automorphism_compatibility σ u) : bilinear_form_automorphism_compatibility (τ * σ) (v * u) := by
  intro n n₀ a a'' b b'' ha hb p p'
  obtain ⟨a', q⟩ := endomorphism_relation_total u (mul_ne_zero two_ne_zero n₀) a
  obtain ⟨b', q'⟩ := endomorphism_relation_total u (mul_ne_zero two_ne_zero n₀) b
  rw [RingAut.mul_apply, k n n₀ a a' b b' ha hb q q', h n n₀ a' a'' b' b'' (q.related_element_preserves_submodule_membership (by positivity) ha)
    (q'.related_element_preserves_submodule_membership (by positivity) hb) (p.right q) (p'.right q')]

private theorem bilinear_form_automorphism_compatibility.inv_2 (h : bilinear_form_automorphism_compatibility σ u) (one : u * v = 1) : bilinear_form_automorphism_compatibility σ⁻¹ v := by
  intro n n₀ a a' b b' ha hb p p'
  rw [← h n n₀ a' a b' b (p.related_element_preserves_submodule_membership (by positivity) ha) (p'.related_element_preserves_submodule_membership (by positivity) hb) (p.inverse_symm one) (p'.inverse_symm one)]
  exact σ.symm_apply_apply _

theorem bilinear_form_automorphism_compatibility.pair_has_inverse (h : bilinear_form_automorphism_compatibility σ u) : ∃ v, u * v = 1 ∧ v * u = 1 := by
  have inj : Function.Injective u := (injective_iff_map_eq_zero u).2 fun y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨n, n₀, hn⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
    have m₀ := mul_ne_zero two_ne_zero n₀
    obtain ⟨a', p⟩ := endomorphism_relation_total u m₀ a
    have k : ∀ x : pair_of_rational_vectors (Fin g), (2 * n) • (((2 * n : ℕ) : ℚ)⁻¹ • x : pair_of_rational_vectors (Fin g)) = x := fun x => by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 m₀)]
    have mem : a' ∈ growth_condition_transcendence_degree_bounds_6 _ := by
      rw [← QuotientAddGroup.eq_zero_iff, ← k a', QuotientAddGroup.mk_nsmul, ← show _ = _ from p, ← map_nsmul,
        ← QuotientAddGroup.mk_nsmul, k, hy]
    have int : ∀ b ∈ growth_condition_transcendence_degree_bounds_6 _, cross_term_matrix a b ∈ AddSubgroup.zmultiples 1 := fun b hb => by
      obtain ⟨b', q⟩ := endomorphism_relation_total u m₀ b
      obtain ⟨s, -, hs, -⟩ := integral_lattice_valuation.integral_pair_integer_invariant mem (one_smul ℕ b' ▸ q.related_element_preserves_submodule_membership m₀ (nsmul_mem hb 1))
      have e := h n n₀ a a' b b' hn (nsmul_mem hb n) p q
      obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.1 (show ex ((cross_term_matrix a b : ℚ) + (cross_term_matrix a b : ℚ)) = 1 from σ.injective (by
        rw [complex_exp_add_complex_exponential_fundamentals, map_mul, e, hs, ← complex_exp_add_complex_exponential_fundamentals, ← two_mul, Rat.cast_intCast, complex_exp_two_mul_integer, map_one]))
      refine ⟨z, (zsmul_one z).trans (Rat.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_))⟩
      rw [Rat.cast_intCast]
      linear_combination -hz
    have unit : ∀ i, (Pi.single i 1 : Fin g → ℚ) ∈ AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1 :=
      fun i => AddSubgroup.single_mem_pi i _ |>.2 fun _ => AddSubgroup.mem_zmultiples 1
    refine (QuotientAddGroup.eq_zero_iff _).2 ⟨fun i _ => ?_, fun i _ => ?_⟩
    · simpa [cross_term_matrix] using int (0, Pi.single i 1) ⟨zero_mem _, unit i⟩
    · simpa [cross_term_matrix] using int (Pi.single i 1, 0) ⟨unit i, zero_mem _⟩
  have mvpoly_eq_sum_monomials_from_support : Function.Surjective u := fun y => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨n, n₀, hn⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
    exact (((lattice_reindexing_linear_maps.finite_cover_structure.torsion_subgroup_finiteness_and_card_bound (g := g) n₀).1.injOn_iff_bijOn_of_mapsTo (f := u) fun y (hy : n • y = 0) =>
      show n • u y = 0 by rw [← map_nsmul, hy, map_zero]).1 inj.injOn).surjOn
        ((QuotientAddGroup.eq_zero_iff _).2 hn : n • (a : quotient_module_type g) = 0) |>.imp fun _ => And.right
  let e := AddEquiv.ofBijective u ⟨inj, mvpoly_eq_sum_monomials_from_support⟩
  exact ⟨e.symm.toAddMonoidHom, AddMonoidHom.ext e.apply_symm_apply, AddMonoidHom.ext e.symm_apply_apply⟩

private theorem exp_sum_eq_prod {I : Type} (s : Finset I) (x : I → ℚ) : ex (∑ i ∈ s, x i : ℚ) = ∏ i ∈ s, ex (x i) := by
  simp only [ex, Rat.cast_sum, Finset.mul_sum, Complex.exp_sum]

private theorem invariant_subspace_bound {h : ℕ} {I : Type} [Fintype I] [DecidableEq I] [MulAction (RingAut ℂ) I]
    (ε : Fin h ≃ Fin g × I) {Ω : I → Matrix (Fin g) (Fin g) ℂ} (sym_implies : ∀ i, symmetric_positive_definite_imaginary (Ω i))
    (m : RingAut ℂ → I → AddMonoid.End (quotient_module_type g)) (one : ∀ i, m 1 i = 1)
    (mul : ∀ σ τ i, m (σ * τ) i = m σ i * m τ (σ⁻¹ • i)) (pair : ∀ σ i, bilinear_form_automorphism_compatibility σ (m σ i))
    {F : I → V (Fin g) → ℂ} (F₀ : ∀ i, F i ≠ 0) (form : ∀ i, is_periodic_function_matrix_quadratic_forms (Ω i) (growth_condition_transcendence_degree_bounds_6 _) (2 ^ 2) (F i))
    (conj : ∀ σ i, ∃ G, is_periodic_function_matrix_quadratic_forms (Ω i) (growth_condition_transcendence_degree_bounds_6 _) (2 ^ 2) G ∧ perm_preserves_agreement_sets σ (m σ i) (F (σ⁻¹ • i)) G) :
    ∃ Y : shimura_data_matrix_quadratic_forms h 1 ⊤,
      {y : I → quotient_module_type g | ∀ σ i, m σ i (y (σ⁻¹ • i)) = y i}.encard ≤ Y.greedy_fix.encard := by
  obtain ⟨Q, hQ⟩ := exists_quotient_ring_equiv_pi ε
  obtain ⟨A, hA⟩ : ∃ A : RingAut ℂ → AddMonoid.End (quotient_module_type h), ∀ σ y i, Q (A σ y) i = m σ i (Q y (σ⁻¹ • i)) :=
    ⟨fun σ => Q.symm.toAddMonoidHom.comp ((AddMonoidHom.pi fun i => (m σ i).comp
      (Pi.evalAddMonoidHom (fun _ => quotient_module_type g) (σ⁻¹ • i))).comp Q.toAddMonoidHom),
      fun σ y i => congrFun (Q.apply_symm_apply _) i⟩
  have existence_of_bilinear_forms : ∀ {σ n a a'}, row_op_closed_property (A σ) n a a' → ∀ i,
      row_op_closed_property (m σ i) n (weighted_homogeneous_decomp_weighted_dehomogenization_cone ε (σ⁻¹ • i) a) (weighted_homogeneous_decomp_weighted_dehomogenization_cone ε i a') := fun {σ n a a'} p i => by
    have := hA σ ((n : ℚ)⁻¹ • a : pair_of_rational_vectors (Fin h)) i
    rw [show _ = _ from p, hQ, hQ] at this
    exact this.symm
  have mem : ∀ {n : ℕ} {a}, n • a ∈ growth_condition_transcendence_degree_bounds_6 (Fin h) → ∀ i, n • weighted_homogeneous_decomp_weighted_dehomogenization_cone ε i a ∈ growth_condition_transcendence_degree_bounds_6 (Fin g) := fun k i =>
    ⟨fun _ _ => k.1 _ trivial, fun _ _ => k.2 _ trivial⟩
  choose G hG carry using conj
  refine ⟨⟨block_diag_submatrix_matrix_quadratic_forms ε Ω, growth_condition_transcendence_degree_bounds_6 _, ⟨⟨fun σ => A σ, AddMonoidHom.ext fun y => Q.injective (funext fun i => ?_)⟩,
    fun σ τ => AddMonoidHom.ext fun y => Q.injective (funext fun i => ?_)⟩, block_diag_preserves_property_matrix_quadratic_forms_2 ε sym_implies, one_ne_zero,
    le_rfl, fun l hl => nsmul_mem hl 1, fun σ a b => ?_, fun σ => ⟨2, two_ne_zero, _, product_of_nonzero_functions_nonzero_matrix_quadratic_forms ε F₀, _,
      product_form_annihilator ε form, product_form_annihilator ε (hG σ), fun a => ?_⟩⟩,
    Set.encard_le_encard_of_injOn (f := Q.symm) (fun y hy σ => Q.injective (funext fun i => ?_)) Q.symm.injective.injOn⟩
  · exact (hA 1 y i).trans (by rw [one, inv_one, one_smul]; rfl)
  · refine (hA (σ * τ) y i).trans (Eq.trans ?_ (hA σ (A τ y) i).symm)
    rw [hA, mul, _root_.mul_inv_rev, mul_smul]
    rfl
  · obtain ⟨n, n₀, ha⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
    obtain ⟨k, k₀, hb⟩ := integral_lattice_valuation.norm_le_one_clears_denominator b
    refine ⟨2 * (n * k), by positivity, fun a' b' p q => ?_⟩
    rw [bilinear_form_decomposition_matrix_quadratic_forms_2 ε, bilinear_form_decomposition_matrix_quadratic_forms_2 ε, exp_sum_eq_prod, exp_sum_eq_prod, map_prod, ← Equiv.prod_comp (MulAction.toPerm σ.1⁻¹)]
    exact Finset.prod_congr rfl fun i _ => pair σ i _ (by positivity) _ _ _ _
      (mem (mul_nsmul a n k ▸ nsmul_mem ha k) _) (mem (mul_smul n k b ▸ nsmul_mem hb n) _) (existence_of_bilinear_forms p i) (existence_of_bilinear_forms q i)
  · obtain ⟨n, n₀, ha⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
    refine ⟨2 * n, by positivity, fun a' p => ?_⟩
    rw [map_prod, ← Equiv.prod_comp (MulAction.toPerm σ.1⁻¹)]
    exact Finset.prod_congr rfl fun i _ => carry σ i n n₀ _ _ (mem ha _) (existence_of_bilinear_forms p i)
  · exact (hA σ _ i).trans (by rw [Q.apply_symm_apply, hy])

theorem fixed_points_monotone_in_index_matrix_quadratic_forms_2 : fixed_points_monotone_in_index_matrix_quadratic_forms_3 := by
  classical
  rintro g Γ ⟨Ω₀, L, α, s₀, k₀, le, ge, pairing, conjugate⟩ index
  obtain rfl : L = growth_condition_transcendence_degree_bounds_6 _ := le.antisymm fun l hl => one_smul ℕ l ▸ ge l hl
  set X : shimura_data_matrix_quadratic_forms g 1 Γ := ⟨Ω₀, _, α, s₀, k₀, le, ge, pairing, conjugate⟩
  have := Subgroup.fintypeOfIndexNeZero index
  choose Ω u sym_implies pair coord using fun i : RingAut ℂ ⧸ Γ => ring_aut_extension_existence s₀ i.out
  choose v right left using fun i => (pair i).pair_has_inverse
  have transport : ∀ i F, is_periodic_function_matrix_quadratic_forms Ω₀ (growth_condition_transcendence_degree_bounds_6 _) (2 ^ 2) F →
      ∃ G, is_periodic_function_matrix_quadratic_forms (Ω i) (growth_condition_transcendence_degree_bounds_6 _) (2 ^ 2) G ∧ perm_preserves_agreement_sets i.out (u i) F G := fun i F hF => by
    obtain ⟨c, -, rfl, -⟩ := X.theta_series_decomposition_even two_ne_zero even_two hF
    choose G hG carry using fun b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (2 * 1) => coord i (project_to_tail b) (antisymmetric_bilinear_lattice.smul_representative_mem two_ne_zero b)
    refine ⟨∑ b, i.out (c b) • G b, (eigenvalue_eigenspace_submodule _ _ _).sum_mem fun b _ => (eigenvalue_eigenspace_submodule _ _ _).smul_mem _ (hG b),
      fun n n₀ a a' ha p => ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    exact Finset.sum_congr rfl fun b _ => congrArg _ (carry b n n₀ a a' ha p)
  let γ (σ : RingAut ℂ) (i : RingAut ℂ ⧸ Γ) : Γ := ⟨i.out⁻¹ * (σ * (σ⁻¹ • i).out), QuotientGroup.eq.1 (by
    rw [← smul_eq_mul, MulAction.Quotient.coe_smul_out, smul_inv_smul, QuotientGroup.out_eq'])⟩
  have split : ∀ σ i, i.out * ((γ σ i).1 * (σ⁻¹ • i).out⁻¹) = σ := fun σ i => by simp [γ, mul_assoc]
  obtain ⟨ρ, hρ, -⟩ := X.galois_representative_exists two_ne_zero even_two
  have base : is_periodic_function_matrix_quadratic_forms Ω₀ (growth_condition_transcendence_degree_bounds_6 _) (2 ^ 2) (embed_option_sigma Ω₀ 2 0) :=
    X.lattice_function_congruence_even even_two fun l _ => ⟨0, by simp [cross_term_matrix]⟩
  choose F form carry using fun i => transport i _ base
  obtain ⟨Y, hY⟩ := invariant_subspace_bound (finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr
    (Finite.equivFinOfCardEq Γ.index_eq_card.symm).symm)) sym_implies (fun σ i => u i * (α (γ σ i) * v (σ⁻¹ • i)))
    (fun i => by rw [show γ 1 i = 1 from Subtype.ext (by simp [γ]), map_one, one_mul, inv_one, one_smul, right])
    (fun σ τ i => by
      rw [show γ (σ * τ) i = γ σ i * γ τ (σ⁻¹ • i) from Subtype.ext (by simp [γ, mul_assoc, mul_smul]), map_mul,
        mul_assoc (u i), mul_assoc (α _) (v _), ← mul_assoc (v _), left, one_mul, _root_.mul_inv_rev, mul_smul,
        mul_assoc])
    (fun σ i => (congrArg (bilinear_form_automorphism_compatibility · _) (split σ i)).mp ((pair i).mul (bilinear_form_automorphism_compatibility.mul
      (fun _ n₀ _ _ _ _ => X.action_relation_ex_compatibility n₀) ((pair _).inv_2 (right _)))))
    (fun i z => theta_nonvanishing_matrix_quadratic_forms_2 s₀ two_ne_zero 0 (vanishing_on_lattice_implies_zero_matrix_quadratic_forms_2 s₀ base.1 fun a => by
      obtain ⟨n, n₀, ha⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
      obtain ⟨a', p⟩ := endomorphism_relation_total (u i) (mul_ne_zero two_ne_zero n₀) a
      exact (map_eq_zero i.out).1 ((carry i n n₀ a a' ha p).trans (congrFun z _)))) form fun σ i =>
    (transport i _ (ρ (γ σ i) ⟨_, base⟩).2).imp fun G k => ⟨k.1, (congrArg (perm_preserves_agreement_sets · _ _ _) (split σ i)).mp
      (k.2.mul (perm_preserves_agreement_sets.mul (fun _ n₀ _ _ => X.equivariance_from_automorphic (ρ (γ σ i) ⟨_, base⟩).2 (hρ _ _) n₀)
        ((carry _).inv_2 (right _))))⟩
  refine ⟨Y, le_trans ?_ hY⟩
  refine Set.encard_le_encard_of_injOn (f := fun y i => u i y) (fun y hy σ i => congrArg (u i)
    ((congrArg (α _) (DFunLike.congr_fun (left _) y)).trans (hy _))) fun x _ y _ e => ?_
  exact (DFunLike.congr_fun (left default) x).symm.trans ((congrArg (v default) (congrFun e default)).trans
    (DFunLike.congr_fun (left default) y))

end matrix_quadratic_forms_2
