import Proofs.etale_denominator_clearing
import Proofs.projection_eval_differentiability
import Proofs.homogeneous_degree_algebra
import Proofs.graded_algebra_evaluation
import Proofs.valuation_lifting_main

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.evaluation_subspace.etale_subring_valuation
open Set Function almost_complex_lattice_automorphic.evaluation_subspace.P almost_complex_lattice_automorphic.existence_large_set
open MvPolynomial (aeval X)
open arithmetic_galois_representation_data (algebraic_closure_Q_in_C structure_equiv_lift arithmetic_data_structure_arithmetic_galois_representation_data Is)
open Algebra (adjoin)
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {n : ℕ} {x : T.X} {f g : T.R} {ι κ : Type}

scoped instance : Algebra algebraic_closure_Q_in_C T.F := (base_ring_to_field_hom T).toAlgebra
scoped instance : CharZero T.F := charZero_of_injective_algebraMap (algebraMap algebraic_closure_Q_in_C T.F).injective
theorem inclusion_map_nonzero_preserved (h : f ≠ 0) : T.ι f ≠ 0 := (map_ne_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).2 h
def valuation_ratio_condition_etale_subring_valuation (z : T.R) (δ : T.R →ₐ[algebraic_closure_Q_in_C] T.F) : Prop := ∀ j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → T.φ (δ f) = T.ι f / T.ι z ^ j
theorem exists_valuation_ratio_hom (h : T.cyclic_vector_property_cartan_subalgebra_spectral 1 g) : ∃ δ, valuation_ratio_condition_etale_subring_valuation g δ := by
  have e : ∀ j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → (Polynomial.eval₂RingHom T.ι (T.ι g)⁻¹).comp T.indicator_nnreal_module_map_teichmuller.toRingHom f = T.ι f / T.ι g ^ j := fun j f a =>
    (congrArg (Polynomial.eval₂ _ _) (structure_equiv_lift.graded_map_of_graded_component a)).trans (by rw [Polynomial.eval₂_monomial, inv_pow, div_eq_mul_inv])
  obtain ⟨δ, p⟩ := bounded_factorial_instance T.φ.injective ((Polynomial.eval₂RingHom T.ι (T.ι g)⁻¹).comp T.indicator_nnreal_module_map_teichmuller.toRingHom) fun f => by
    obtain ⟨N, a, b, rfl⟩ := T.to_onnf_abbrev f
    rw [map_sum]
    exact sum_mem fun j _ => (T.range_characterization_of_embedding _).2 ⟨j, _, _, b j, one_mul j ▸ structure_equiv_lift.trace_power_mul_index h j, by rw [e j _ (b j), map_pow]⟩
  exact ⟨⟨δ, fun q => T.φ.injective (((p _).trans (e 0 _ (graded_component_zero_of_algebra_map q))).trans
    (Eq.trans (by rw [pow_zero, div_one]) (phi_of_base_ring_hom q).symm))⟩,
    fun j f a => (p f).trans (e j f a)⟩
theorem val_of_algebra_map (A : Subgroup T.G) (x : T.X) (q : algebraic_closure_Q_in_C) : Val A x (algebraMap algebraic_closure_Q_in_C T.F q) q :=
  ⟨0, _, fun g _ => (T.ρ g).commutes q, 1, valuation_set_contains_one_frame_derivation_lift_2, graded_component_zero_of_algebra_map _, one_is_homogeneous_zero_frame_derivation_lift_3, by simp, by
    rw [map_one, mul_one]; exact phi_of_base_ring_hom q, by simp⟩
theorem val_scalar_mul_invariant {A : Subgroup T.G} {a z} (s : ℂˣ) : Val A x a z → Val A (s • x) a z := fun ⟨j, f, a, g, b, c, d, e, p, q⟩ =>
  ⟨j, f, a, g, b, c, d, (d s x).trans_ne (mul_ne_zero (pow_ne_zero _ s.ne_zero) e), p, by
    rw [homogeneous_degree_char.1 c, homogeneous_degree_char.1 d, ← q, mul_left_comm]⟩
theorem val_trivial_nonvanishing {a z} (h : Val ⊥ x a z) (g_at_base : g ≠ 0) (e : T.φ a = T.ι f / T.ι g) (p : T.ev x f ≠ 0) : T.ev x g ≠ 0 := by
  obtain ⟨j, f', -, g', -, -, -, q, r, -⟩ := h
  rw [e, div_mul_eq_mul_div, div_eq_iff (inclusion_map_nonzero_preserved g_at_base), ← map_mul, ← map_mul] at r
  exact right_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne (local_inclusion_map_is_injective_graded_algebra_evaluation_complex r ▸ (map_mul _ _ _).trans_ne (mul_ne_zero p q)))

variable (m) in
def p_adic_valuation_bound_spectral_decomposition_core (f g : T.R) : Prop := ∃ k, ∃ q ∈ adjoin algebraic_closure_Q_in_C (range m.z), g ^ k = f * q
theorem matrix_int_cast (i : m.κ) : m.z i ∈ adjoin algebraic_closure_Q_in_C (range m.z) := Algebra.subset_adjoin ⟨i, rfl⟩
theorem p_adic_valuation_bound_spectral_decomposition_core.height_prod_le {s : Finset ι} {f : ι → T.R} (h : ∀ i ∈ s, p_adic_valuation_bound_spectral_decomposition_core m (f i) g) : p_adic_valuation_bound_spectral_decomposition_core m (∏ i ∈ s, f i) g :=
  Finset.prod_induction f (p_adic_valuation_bound_spectral_decomposition_core m · g) (fun _ _ ⟨k, q, a, b⟩ ⟨k', q', a', b'⟩ =>
    ⟨k + k', _, mul_mem a a', by rw [pow_add, b, b', mul_mul_mul_comm]⟩) ⟨0, 1, one_mem _, by simp⟩ h
theorem p_adic_valuation_bound_spectral_decomposition_core.trans {u : T.R} : p_adic_valuation_bound_spectral_decomposition_core m f g → p_adic_valuation_bound_spectral_decomposition_core m g u → p_adic_valuation_bound_spectral_decomposition_core m f u := fun ⟨k, _, a, b⟩ ⟨k', _, a', b'⟩ =>
  ⟨k' * k, _, mul_mem a (pow_mem a' k), by rw [pow_mul, b', mul_pow, b, mul_assoc]⟩
theorem factor_divides_prod {s : Finset ι} {f : ι → T.R} (h : ∀ i, f i ∈ adjoin algebraic_closure_Q_in_C (range m.z)) {i : ι} (p : i ∈ s) :
    p_adic_valuation_bound_spectral_decomposition_core m (f i) (∏ i ∈ s, f i) := by
  classical
  exact ⟨1, _, prod_mem fun i _ => h i, by rw [pow_one, Finset.mul_prod_erase _ _ p]⟩

theorem Z_F_family {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {ε : m.κ ≃ Fin (C.r 3)} (is : Is o 1 C 3 m) (li : valuation_lifting.linear_constraints C o m ε) :
    (∀ c ∈ m.χ, ∃ A ∈ C.𝒯 3, ∀ l ∈ A, p_adic_valuation_bound_spectral_decomposition_core m (m.z (ε.symm l)) (m.monomial_two_var c)) ∧
      ∀ A ∈ C.𝒯 3, ∀ i, ∃ c ∈ m.χ, p_adic_valuation_bound_spectral_decomposition_core m (m.monomial_two_var c) (∏ l ∈ insert i A, m.z (ε.symm l)) := by
  classical
  obtain ⟨a, e, v1, v2, v3⟩ := is.deriv_coefficient_vanishing
  obtain ⟨-, b, hb⟩ := li
  have rel : ∀ i, m.z i ^ (a + 2) = m.z (e.symm fun _ => ε i) * ∏ j, m.z (ε.symm (e i j)) := fun i => structure_equiv_lift.ev_eq_implies_f_eq_f fun x => by
    obtain ⟨s, p⟩ := v1 x
    obtain ⟨t, q⟩ := (o.im.2 _ _).1 (o.sc _ (proj_mem_domain o x)).1
    have r : ∀ i, T.ev x (m.z i) = t * b * C.θ 3 (o.pr x) (ε i) := fun i => (congrArg (T.ev · _) q).trans (by
      rw [homogeneous_degree_char.1 (m.integer_matrix_one i), hb _ (proj_mem_domain o x), pow_one, mul_assoc])
    rw [show matrix_degree_bounded.transpose_2 1 (o.pr x) = o.pr x from (congrArg (Matrix.mulVec · _) L.coe_matrix_one).trans (Matrix.one_mulVec _)] at p
    rw [pow_succ, map_mul, map_pow, map_mul, map_prod, p (e.symm _), congrArg₂ (· ^ (a + 1) * ·) (r i) (p i)]
    simp only [r, Equiv.apply_symm_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    ring
  refine ⟨fun c h => ((v3 c).1 h).2.imp fun A h => ⟨h.1, fun l p => ?_⟩, fun A h i => ⟨.single (e.symm fun _ => i) (m.e - A.card) +
    ∑ l ∈ A, .single (e.symm fun _ => l) 1, (v3 _).2 ⟨by
      simp only [map_add, map_sum, Finsupp.degree_single, Finset.sum_const, smul_eq_mul, mul_one, Nat.sub_add_cancel (v2 A h)],
      A, h, fun l p => ⟨e.symm fun _ => l,
      Finsupp.mem_support_iff.2 (Nat.pos_iff_ne_zero.1 (Nat.add_pos_right _ ?_)), 0, by simp⟩⟩, p_adic_valuation_bound_spectral_decomposition_core.height_prod_le fun k p => ?_⟩⟩
  · obtain ⟨i, q, j, rfl⟩ := h.2 l p
    exact ((factor_divides_prod (f := fun j => m.z (ε.symm (e i j))) (fun _ => matrix_int_cast _) (Finset.mem_univ j)).trans
      ⟨_, _, matrix_int_cast _, (rel i).trans (mul_comm _ _)⟩).trans (p_adic_valuation_bound_spectral_decomposition_core.trans ⟨1, _, pow_mem (matrix_int_cast i) (c i - 1), by
        rw [pow_one, mul_pow_sub_one (Finsupp.mem_support_iff.1 q)]⟩ (factor_divides_prod (fun i => pow_mem (matrix_int_cast i) (c i)) q))
  · rw [Finsupp.finset_sum_apply]
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨l, p, by simp⟩
  · obtain ⟨l, q, rfl⟩ : ∃ l ∈ insert i A, k = e.symm fun _ => l := by
      by_contra! z
      rw [Finset.forall_mem_insert] at z
      exact Finsupp.mem_support_iff.1 p (by
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne z.1, Finsupp.finset_sum_apply,
          Finset.sum_eq_zero fun l q => Finsupp.single_eq_of_ne (z.2 l q), add_zero])
    exact p_adic_valuation_bound_spectral_decomposition_core.trans ⟨_, 1, one_mem _, (mul_one _).symm⟩ (p_adic_valuation_bound_spectral_decomposition_core.trans ⟨_, _, prod_mem fun _ _ => matrix_int_cast _,
      ε.apply_symm_apply l ▸ rel (ε.symm l)⟩ (factor_divides_prod (f := fun l => m.z (ε.symm l)) (fun _ => matrix_int_cast _) q))
theorem adjoin_element_is_aeval (ε : m.κ ≃ κ) (h : f ∈ adjoin algebraic_closure_Q_in_C (range m.z)) : ∃ Q : MvPolynomial κ algebraic_closure_Q_in_C, aeval (m.z ∘ ε.symm) Q = f :=
  eta_in_adjoin_extension.1 (by rwa [ε.symm.surjective.range_comp])
theorem divides_power_poly (ε : m.κ ≃ κ) {j e : ℕ} (a : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (b : T.cyclic_vector_property_cartan_subalgebra_spectral e g) (p : g ∈ adjoin algebraic_closure_Q_in_C (range m.z)) (h : p_adic_valuation_bound_spectral_decomposition_core m f g) :
    ∃ (k d : ℕ) (Q : MvPolynomial κ algebraic_closure_Q_in_C), Q.IsHomogeneous d ∧ f * aeval (m.z ∘ ε.symm) Q = g ^ (k + 1) := by
  obtain ⟨k, q, q_bracket_bound, pm_identity⟩ := h
  obtain ⟨Q, hQ⟩ := adjoin_element_is_aeval ε (mul_mem q_bracket_bound p)
  have r := fun i => structure_equiv_lift.graded_map_of_graded_component ((congrArg (T.cyclic_vector_property_cartan_subalgebra_spectral i) (MvPolynomial.aeval_rename ε.symm m.z (MvPolynomial.homogeneousComponent i Q))).mp
    (aeval_homogeneous_degree m (MvPolynomial.homogeneousComponent_isHomogeneous i Q).rename_isHomogeneous))
  have := structure_equiv_lift.graded_map_of_graded_component (structure_equiv_lift.trace_power_mul_index b (k + 1))
  conv_lhs at this => rw [pow_succ, pm_identity, mul_assoc, ← hQ, map_mul, structure_equiv_lift.graded_map_of_graded_component a, ← Q.sum_homogeneousComponent]
  replace this := congrArg (·.coeff (e * (k + 1))) this
  simp only [map_sum, r, ← Polynomial.C_mul_X_pow_eq_monomial (a := f), mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul', Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_true] at this
  split_ifs at this
  exacts [⟨k, _, _, MvPolynomial.homogeneousComponent_isHomogeneous _ Q, this⟩,
    ⟨k, 0, 0, MvPolynomial.isHomogeneous_zero _ _ _, by rwa [map_zero]⟩,
    ⟨k, 0, 0, MvPolynomial.isHomogeneous_zero _ _ _, by rwa [map_zero]⟩]
theorem power_expansion_in_adjoin (ε : m.κ ≃ κ) [Fintype ι] {u b : ι → T.R} (hu : ∀ j, u j ∈ adjoin algebraic_closure_Q_in_C (range m.z)) (hb : ∀ j, b j ∈ T.span_implies m.Γ) {k : ℕ}
    (e : f ^ k = ∑ j, b j * u j) (p : g ∈ adjoin algebraic_closure_Q_in_C (range m.z)) (h : p_adic_valuation_bound_spectral_decomposition_core m f g) (r : ι → ℕ) :
    ∃ (M : ℕ) (c : ι → MvPolynomial κ algebraic_closure_Q_in_C), g ^ M = ∑ j, aeval (m.z ∘ ε.symm) (c j) * u j ^ r j := by
  obtain ⟨l, q, q_bracket_bound, pm_identity⟩ := h
  let I : Ideal (adjoin algebraic_closure_Q_in_C (range m.z)) := .span (range fun j => ⟨u j, hu j⟩ ^ r j)
  obtain ⟨M, hM⟩ := Ideal.mem_radical_of_pow_mem (I := I) (x := ⟨g, p⟩) (m := l * k) ((congrArg (· ∈ I.radical) (Subtype.ext (by
    simp [pow_mul, pm_identity, mul_pow, e]))).mp (I.radical.mul_mem_right (⟨q, q_bracket_bound⟩ ^ k) (I.radical.sum_mem (t := .univ) fun j _ =>
      I.radical.mul_mem_left ⟨_, (m.full _).1 (hb j)⟩ (b := ⟨u j, hu j⟩) ⟨r j, Ideal.subset_span ⟨j, rfl⟩⟩)))
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hM
  choose Q hQ using fun j => adjoin_element_is_aeval ε (c j).2
  exact ⟨M, Q, by simpa [hQ] using congrArg Subtype.val hc.symm⟩

variable (a : extended_chart_data m n) {δ : T.R →ₐ[algebraic_closure_Q_in_C] T.F} (h : valuation_ratio_condition_etale_subring_valuation (m.z (a.I 0)) δ)
theorem u_is_closed : a.u ∈ Subring.closure (algebraMap algebraic_closure_Q_in_C T.R '' a.cs ∪ range m.z) ∧
    ∃ c ∈ m.χ, p_adic_valuation_bound_spectral_decomposition_core m (m.z (a.I 0)) a.u ∧ p_adic_valuation_bound_spectral_decomposition_core m (m.monomial_two_var c) a.u ∧ (a.u ≠ 0 → m.z (a.I 0) ≠ 0) := by
  obtain ⟨c, p, u, e, s⟩ := a.hu.2
  have z := fun i => Subring.subset_closure (s := algebraMap algebraic_closure_Q_in_C T.R '' a.cs ∪ range m.z) (.inr ⟨i, rfl⟩)
  have l := (Subring.closure_le (t := (adjoin algebraic_closure_Q_in_C (range m.z)).toSubring) (s := algebraMap algebraic_closure_Q_in_C T.R '' a.cs ∪ range m.z)).2 (by
    rintro _ (⟨q, -, rfl⟩ | ⟨i, rfl⟩); exacts [Subalgebra.algebraMap_mem _ q, matrix_int_cast i])
  have k : m.monomial_two_var c ∈ _ := prod_mem fun i _ => pow_mem (z i) _
  exact ⟨e ▸ mul_mem (mul_mem (mul_mem (z _) (s (.inr rfl))) k) (s (.inl rfl)), c, p,
    ⟨1, _, l (mul_mem (mul_mem (s (.inr rfl)) k) (s (.inl rfl))), by rw [e]; ring⟩,
    ⟨1, _, l (mul_mem (mul_mem (z (a.I 0)) (s (.inr rfl))) (s (.inl rfl))), by rw [e]; ring⟩, fun h z => h (by simp [e, z])⟩
include h
theorem ad_characterization : a.A = .closure (insert (δ a.u)⁻¹ (algebraMap algebraic_closure_Q_in_C T.F '' a.cs ∪ range fun i => δ (m.z i))) :=
  SetLike.coe_injective (image_injective.2 T.φ.injective (congrArg (fun S : Subring T.Ω => (S : Set T.Ω)) (a.hA.trans (Eq.trans (by
    simp only [image_insert_eq, image_union, image_image, ← range_comp', map_inv₀, h _ _ a.hu.1, inv_div, fun i => h _ _ (m.integer_matrix_one i),
      pow_one, show ∀ q, T.φ (algebraMap algebraic_closure_Q_in_C T.F q) = _ from phi_of_base_ring_hom]) (T.φ.map_closure _).symm))))
theorem evaluation_nonzero_etale_subring_valuation (u0 : a.u ≠ 0) (v : ∀ f ∈ a.A, ∃ z, Val ⊥ x f z) : T.ev x a.u ≠ 0 := by
  rw [ad_characterization a h] at v
  obtain ⟨c, p, q⟩ := ((m.special_mu_set _).1 ⟨x, rfl⟩).1
  obtain ⟨i, r⟩ := Finsupp.support_nonempty_iff.2 fun z : c = 0 => m.degree_eq_e.1.ne' ((m.degree_eq_e.2 c p).symm.trans (by simp [z]))
  exact val_trivial_nonvanishing (v _ (Subring.subset_closure (.inl rfl))).choose_spec u0 (by rw [map_inv₀, h _ _ a.hu.1, inv_div, ← map_pow])
    ((map_pow _ _ _).trans_ne (pow_ne_zero _ (val_trivial_nonvanishing (v _ (Subring.subset_closure (.inr (.inr ⟨i, rfl⟩)))).choose_spec
      ((u_is_closed a).2.choose_spec.2.2.2 u0) (by rw [h _ _ (m.integer_matrix_one i), pow_one]) (q i r))))
omit h in
def eqv_scaling (δ : T.R →ₐ[algebraic_closure_Q_in_C] T.F) (γ : ι → algebraic_closure_Q_in_C) : ι ⊕ Option m.κ → T.F :=
  Sum.elim (algebraMap algebraic_closure_Q_in_C T.F ∘ γ) fun o => o.elim (δ a.u)⁻¹ fun i => δ (m.z i)
theorem ring1 {O : Type} [CommRing O] (j : O →+* algebraic_closure_Q_in_C) {γ : ι → O} (hγ : Submodule.span ℤ (range γ) = ⊤) {N : ℕ} (triangular_action_conditions : 0 < N)
    (cs : ∀ q ∈ a.cs, ∃ b, j b = N * q) {S : Subring T.F} (hS : S = pure_shimura_bounds_composite_structure (eqv_scaling a δ (j ∘ γ)) N) :
    (∀ b, algebraMap algebraic_closure_Q_in_C T.F (j b) ∈ S) ∧ a.A ≤ S ∧ (∀ B : Subring T.F, a.A ≤ B →
      (∀ q, algebraMap algebraic_closure_Q_in_C T.F q ∈ S → algebraMap algebraic_closure_Q_in_C T.F q ∈ B) → S ≤ B) ∧ (∀ i, ∀ f ∈ S, a.d i f ∈ S) ∧ ∀ k, a.u ≠ 0 →
        S = .closure (range ((algebraMap algebraic_closure_Q_in_C T.F).comp j) ∪ (range fun i => δ (m.z i)) ∪ {(N : T.F)⁻¹, (N * δ a.u ^ (k + 1))⁻¹}) := by
  have n0 : (N : T.F) ≠ 0 := Nat.cast_ne_zero.2 triangular_action_conditions.ne'
  have w := hS ▸ mem_subring_gen_inv_N_range (eqv_scaling a δ (j ∘ γ)) N
  have i := hS ▸ inv_N_mem_subring_gen (eqv_scaling a δ (j ∘ γ)) N
  have s1 : ∀ b, algebraMap algebraic_closure_Q_in_C T.F (j b) ∈ S := fun b => (Submodule.span_le
    (p := (S.comap ((algebraMap algebraic_closure_Q_in_C T.F).comp j)).toAddSubgroup.toIntSubmodule)).2 (range_subset_iff.2 fun l => w (.inl l)) (hγ.ge trivial)
  have c : ∀ B : Subring T.F, (N : T.F)⁻¹ ∈ B → (∀ b, algebraMap algebraic_closure_Q_in_C T.F (j b) ∈ B) → ∀ q ∈ a.cs, algebraMap algebraic_closure_Q_in_C T.F q ∈ B :=
    fun B p r q e => let ⟨b, t⟩ := cs q e
      (congrArg (· ∈ B) (by rw [t, map_mul, map_natCast, inv_mul_cancel_left₀ n0])).mp (mul_mem p (r b))
  have s2 : a.A ≤ S := (ad_characterization a h).trans_le (Subring.closure_le.2 (insert_subset (w (.inr none))
    (union_subset (image_subset_iff.2 (c S i s1)) (range_subset_iff.2 fun l => w (.inr (some l))))))
  have cancellation_mod_three : ∀ B : Subring T.F, a.A ≤ B → (∀ q, algebraMap algebraic_closure_Q_in_C T.F q ∈ S → algebraMap algebraic_closure_Q_in_C T.F q ∈ B) → S ≤ B := fun B p q =>
    have e : algebraMap algebraic_closure_Q_in_C T.F (N : algebraic_closure_Q_in_C)⁻¹ = (N : T.F)⁻¹ := by rw [map_inv₀, map_natCast]
    have r := Subring.closure_le.1 ((ad_characterization a h).ge.trans p)
    hS.trans_le (Subring.closure_le.2 (insert_subset (e ▸ q _ (e.symm ▸ i)) (range_subset_iff.2 fun
      | .inl _ => q _ (s1 _)
      | .inr none => r (.inl rfl)
      | .inr (some l) => r (.inr (.inr ⟨l, rfl⟩)))))
  refine ⟨s1, s2, cancellation_mod_three, fun l f p => (cancellation_mod_three
    { carrier := {f | f ∈ S ∧ a.d l f ∈ S}
      mul_mem' := fun p q => ⟨mul_mem p.1 q.1, by rw [Derivation.leibniz]; exact add_mem (mul_mem p.1 q.2) (mul_mem q.1 p.2)⟩
      one_mem' := ⟨one_mem _, by simp⟩
      add_mem' := fun p q => ⟨add_mem p.1 q.1, by rw [map_add]; exact add_mem p.2 q.2⟩
      zero_mem' := ⟨zero_mem _, by simp⟩
      neg_mem' := fun p => ⟨neg_mem p.1, by rw [map_neg]; exact neg_mem p.2⟩ } (fun f p => ⟨s2 p, s2 (a.st l f p)⟩)
    (fun q p => ⟨p, by rw [derivation_vanishes_on_ring_hom_image_frame_derivation_lift_3]; exact zero_mem _⟩) p).2, fun k u0 => le_antisymm ?_ (Subring.closure_le.2 (union_subset
      (union_subset (range_subset_iff.2 s1) (range_subset_iff.2 fun l => w (.inr (some l)))) (insert_subset i (singleton_subset_iff.2
        (by rw [mul_inv, ← inv_pow]; exact mul_mem i (pow_mem (w (.inr none)) _))))))⟩
  have t := Subring.subset_closure (s := range ((algebraMap algebraic_closure_Q_in_C T.F).comp j) ∪ (range fun i => δ (m.z i)) ∪
    {(N : T.F)⁻¹, (N * δ a.u ^ (k + 1))⁻¹})
  generalize Subring.closure (R := T.F) _ = B at t
  have d0 : δ a.u ≠ 0 := (map_ne_zero T.φ).1 (h _ _ a.hu.1 ▸ div_ne_zero (inclusion_map_nonzero_preserved u0)
    (pow_ne_zero _ (inclusion_map_nonzero_preserved ((u_is_closed a).2.choose_spec.2.2.2 u0))))
  have du : δ a.u ∈ B := (Subring.closure_le (t := B.comap δ.toRingHom)).2 (union_subset (image_subset_iff.2 fun q e =>
    (congrArg (· ∈ B) (δ.commutes q)).mpr (c B (t (.inr (.inl rfl))) (fun b => t (.inl (.inl ⟨b, rfl⟩))) q e))
      (range_subset_iff.2 fun l => t (.inl (.inr ⟨l, rfl⟩)))) (u_is_closed a).1
  exact hS.trans_le (Subring.closure_le.2 (insert_subset (t (.inr (.inl rfl))) (range_subset_iff.2 fun
    | .inl _ => t (.inl (.inl ⟨_, rfl⟩))
    | .inr none => (congrArg (· ∈ B) (show _ = (δ a.u)⁻¹ by field_simp; ring)).mp
        (mul_mem (t (.inr (.inr rfl))) (mul_mem (natCast_mem B N) (pow_mem du k)))
    | .inr (some l) => t (.inl (.inr ⟨l, rfl⟩)))))

end almost_complex_lattice_automorphic.evaluation_subspace.etale_subring_valuation
