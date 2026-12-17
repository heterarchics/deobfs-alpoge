import Proofs.local_global_transfer

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A data_bundle_almost_complex_lattice_automorphic
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound total_variable_type)
open MvPolynomial (X)
open Ideal (mem_span_singleton)
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {M L L' : ℕ} {α : sq_matrix D.n ℚ} {κ : sq_matrix D.n (contraction_like_map p)}
  {y : vec_2 D.n ℝ} {γ : gl_int D.n}

theorem co_single_index_eq_pi {a : partition_data e L} {ξ E i f} (c : total_variable_type a i f) (u : a.is_pull_family ξ y E) : ξ (f i) = 1 :=
  Subtype.ext (((c _ _ _ u).2 i).trans (div_self (c _ _ _ u).1.2.1))
theorem cross_evaluation_commutativity {a : partition_data e L} {b : partition_data e L'} {ξ index_map_2 E E' i f i' f'} (g : γ ∈ D.tag_of 3) (c : total_variable_type a i f) (c' : total_variable_type b i' f')
    (u : a.is_pull_family ξ y E) (u' : b.is_pull_family index_map_2 (multiplicative_action_instance γ y) E') (l l') : ξ (f l) * index_map_2 (f' l') = ξ (f l') * index_map_2 (f' l) := by
  obtain ⟨s, -, h⟩ := ((𝒞.base 3 three_pos dvd_rfl).1.sep y (convergence_implies_membership_idempotent_eigenvalue_bounds (convergence_from u)) _ (convergence_implies_membership_idempotent_eigenvalue_bounds (convergence_from u'))).2 ⟨γ, g, rfl⟩
  refine Subtype.ext (show (ξ (f l) : ℂ) * index_map_2 (f' l') = ξ (f l') * index_map_2 (f' l) from ?_)
  rw [(c _ _ _ u).2, (c _ _ _ u).2, (c' _ _ _ u').2, (c' _ _ _ u').2]
  ring_nf
  rw [congrFun h l, congrFun h l', Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring
theorem alpha_is_gamma_image (h3 : 3 < p) (l : 3 ∣ L) {a b : partition_data e L} {ξ index_map_2 Γ} (k : κ ∈ unit_approximation_set D p 3) (t : principal_element_conditions e 0 a b κ α y ξ index_map_2 Γ) :
    ∃ γ ∈ D.tag_of 3, α = int_vec_to_rat γ :=
  lift_to_set_member t.1 (Nat.coprime_one_left p) three_pos (abs_le_one_cases h3) (power_construction_in_modular_set t.1 (equiv_from_data three_pos (relation_M_transitive (rel_divisor_down l t.2.1) (by
    rw [map_preserves_one_p_adic_valuation_galois_2]; exact k.2.1))))
theorem Z_satisfies_relation (h3 : 3 < p) (c : M.Coprime p) {a : partition_data e (3 * M)} {ξ index_map_2 E E'} (g : γ ∈ D.tag_of 3) (u : a.is_pull_family ξ y E)
    (u' : a.is_pull_family index_map_2 (multiplicative_action_instance γ y) E') (n : bounded_integer_matrix_independent_structure ξ index_map_2) : γ ∈ D.tag_of (3 * M) ∧ ξ = index_map_2 ∧ E' * le_pow_base_bound (int_vec_to_rat γ) = E := by
  have g' := (((e.M_of.sub_fin_succ M 0 c).1 y y (approximation_from_convergence (convergence_from u))).2 γ g (approximation_symm (good_theta_instance u u' n))).1
  have v := congruence_group_action_mul g' u'
  obtain rfl := ((a.p_adic_norm_bound ξ y E u y).1 (approximation_from_convergence (convergence_from u))).unique ⟨⟨E, u⟩, bounded_integer_matrix_independent_structure.identity_2⟩ ⟨⟨_, v⟩, n⟩
  exact ⟨g', rfl, unique_idempotent_eigenvalue_bounds h3 (dvd_mul_right _ _) v u⟩
theorem congruence_implies_equivalence {R : Type} [CommRing R] {ξ index_map_2 : R →+* e.w.V} (h : ∀ s, (p : e.w.V) ∣ ξ s - index_map_2 s) : bounded_integer_matrix_independent_structure ξ index_map_2 := fun s => by
  obtain ⟨w, h⟩ := h s
  rw [show (ξ s - index_map_2 s : ℂ) = p * w from congrArg Subtype.val h, map_mul]
  exact (mul_le_of_le_one_right' (e.w.V.valuation_le_one w)).trans_lt e.w.lt
theorem bezout_with_ring_homomorphism_property (term_soudpy : etale_standard_property) {a : partition_data e L} (m : a ∈ e.𝒜 L) {i f} (c : total_variable_type a i f) : ∃ (n : ℕ) (u u' : Fin n → a.R),
    (p : a.R) ∣ ∑ l, u l * u' l - 1 ∧ ∀ (T : Type) [CommRing T] (x x' : a.R →+* T), (∀ j, (p : T) ∣ x (f j) - x' (f j)) →
      ∀ s, (p : T) ∣ (∑ l, x (u l) * x' (u' l)) * (x s - x' s) := by
  obtain ⟨h, hm, etale_and_subring⟩ := e.full_system_cond.eta L a m i f c
  obtain ⟨n, b, b', s1, k⟩ := term_soudpy _ _ _ etale_and_subring
  choose u hu using fun l => Ideal.Quotient.mk_surjective (b l)
  choose u' hu' using fun l => Ideal.Quotient.mk_surjective (b' l)
  refine ⟨n, u, u', mem_span_singleton.1 (Ideal.Quotient.eq.1 (by simp only [map_sum, map_mul, hu, hu', s1, map_one])),
    fun T _ x x' o s => mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)⟩
  let q := fun x : a.R →+* T => Ideal.quotientMap (project_onto_lie_g p T) x (almost_complex_lattice_automorphic.weight_decomposition_data.span_t_le_R_one x)
  have r : (Set.range fun j => Ideal.Quotient.mk (project_onto_lie_g p a.R) (f j)) ⊆ ↑((q x).eqLocus (q x')) := by
    rintro _ ⟨j, rfl⟩
    exact Ideal.Quotient.eq.2 (mem_span_singleton.2 (o j))
  have r' : q x h⁻¹.1 = q x' h⁻¹.1 := left_inv_eq_right_inv (a := q x h.1) (by rw [← map_mul, h.inv_mul, map_one]) (by
    rw [show q x h.1 = q x' h.1 from Subring.closure_le.2 r hm, ← map_mul, h.mul_inv, map_one])
  have := k _ (q x) (q x') (RingHom.ext fun z => Subring.closure_le.2 (Set.insert_subset r' r) z.2) (Ideal.Quotient.mk _ s)
  simp only [← hu, ← hu', q, Ideal.quotientMap_mk] at this
  simp only [map_mul, map_sum, map_sub, this]
theorem local_ring_dichotomy {R T : Type} [CommRing R] [CommRing T] [IsLocalRing T] {n : ℕ} {u u' : Fin n → R} (h : (p : R) ∣ ∑ l, u l * u' l - 1)
    {x x' : R →+* T} (k : ∀ s, (p : T) ∣ (∑ l, x (u l) * x' (u' l)) * (x s - x' s)) :
    (p : T) ∣ ∑ l, x (u l) * x' (u' l) ∨ ∀ s, (p : T) ∣ x s - x' s := by
  refine (IsLocalRing.isUnit_or_isUnit_one_sub_self (∑ l, x (u l) * x' (u' l))).symm.imp (fun v => v.dvd_mul_right.1 ?_)
    fun v s => v.dvd_mul_left.1 (k s)
  convert dvd_sub (Finset.dvd_sum (s := Finset.univ) fun l _ => (k (u' l)).mul_left (x (u l)))
    ((map_dvd_2 x h).mul_left (∑ l, x (u l) * x' (u' l))) using 1
  generalize hε : ∑ l, x (u l) * x' (u' l) = ε
  simp only [mul_left_comm _ ε, ← Finset.mul_sum, mul_sub (x _), Finset.sum_sub_distrib, hε, map_sub, map_sum, map_mul, map_one]
  ring
theorem bezout_with_gamma_dichotomy (term_soudpy : etale_standard_property) (h3 : 3 < p) (c : M.Coprime p) {a : partition_data e (3 * M)} (m : a ∈ e.𝒜 _) : ∃ (n : ℕ) (u u' : Fin n → a.R),
    (p : a.R) ∣ ∑ l, u l * u' l - 1 ∧ ∀ γ ∈ D.tag_of 3, ∀ ξ index_map_2 y E E', a.is_pull_family ξ y E → a.is_pull_family index_map_2 (multiplicative_action_instance γ y) E' →
      (p : e.w.V) ∣ ∑ l, ξ (u l) * index_map_2 (u' l) ∨ γ ∈ D.tag_of (3 * M) ∧ ξ = index_map_2 ∧ E' * le_pow_base_bound (int_vec_to_rat γ) = E := by
  obtain ⟨i, f, o, -⟩ := e.full_system_cond.fn _ a m
  obtain ⟨n, u, u', h, k⟩ := bezout_with_ring_homomorphism_property term_soudpy m o
  refine ⟨n, u, u', h, fun γ g ξ index_map_2 y E E' v v' => (local_ring_dichotomy h (k _ ξ index_map_2 fun j => ?_)).imp_right fun w => Z_satisfies_relation h3 c g v v' (congruence_implies_equivalence w)⟩
  have := cross_evaluation_commutativity g o o v v' j i
  rw [co_single_index_eq_pi o v, co_single_index_eq_pi o v', mul_one, one_mul] at this
  rw [this, sub_self]
  exact dvd_zero _

theorem inst_mem_setOf (term_soudpy : etale_standard_property) : uniqueness_via_bilinear_form := Q_holds_for_large_primes fun D 𝒞 p _ e _ h3 M c a m A _ j pa κ k => by
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  refine ⟨fun b _ x x' g i f i' f' P o o' r r' => sub_eq_zero.1 (krull_intersection_zero pa fun n => ?_), ?_⟩
  · have := P n (X (.inl (f r)) * X (.inr (.inl (f' r'))) - X (.inl (f r')) * X (.inr (.inl (f' r)))) fun α y ξ index_map_2 Γ _ t => by
      obtain ⟨γ, g, rfl⟩ := alpha_is_gamma_image h3 l k t
      obtain ⟨-, -, E, E', u, u', -⟩ := t
      simp [val, cross_evaluation_commutativity g o o' u (hom_group_action_equiv γ y ▸ u') r r']
    simpa [val] using this
  obtain ⟨n, u, u', h, s⟩ := bezout_with_gamma_dichotomy term_soudpy h3 c m
  refine ⟨n, u, u', h, fun x x' g P v _ => ?_⟩
  have key : ∀ G, (∀ ξ, p_adic_approximation_p_adic_valuation_galois_2 (3 * M) κ 1 → val e a a e.ι ξ ξ 1 G = 0) → val e a a j x x' g G = 0 := fun G w => krull_intersection_zero pa fun i => by
    have q : ∀ (B : Type) [CommRing B] (j : e.W →+* B) x x' g, val e a a j x x' g
        ((∑ l, X (.inl (u l)) * X (.inr (.inl (u' l)))) ^ i * G) = (∑ l, x (u l) * x' (u' l)) ^ i * val e a a j x x' g G :=
      fun B _ j x x' g => by simp [val, MvPolynomial.eval₂_sum]
    refine (v.pow i).dvd_mul_left.1 (q A j x x' g ▸ P i _ fun α y ξ index_map_2 Γ _ t => ?_)
    obtain ⟨γ, g, rfl⟩ := alpha_is_gamma_image h3 l k t
    obtain ⟨-, t, E, E', o, o', z⟩ := t
    rw [q]
    obtain d | ⟨g', rfl, d⟩ := s γ g ξ index_map_2 y E E' o (hom_group_action_equiv γ y ▸ o')
    · exact (pow_dvd_pow_of_dvd d i).mul_right _
    obtain rfl : Γ = 1 := Matrix.map_injective e.w.V.subtype_injective (matrix_congruence_left_cancellation o (by
      beta_reduce
      rw [← z, d, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, mul_zero, pow_zero, one_smul]))
    rw [w ξ (relation_M_transitive (relation_M_symmetric t) (embed_det_is_unit g' hasDerivAt_product_scaled)), mul_zero]
    exact dvd_zero _
  refine ⟨RingHom.ext fun r => sub_eq_zero.1 ?_, Matrix.ext fun i i' => sub_eq_zero.1 ?_, by_contra fun z => ?_⟩
  · have := key (X (.inl r) - X (.inr (.inl r))) fun _ _ => by simp [val]
    rwa [val, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X] at this
  · have := key (X (.inr (.inr (i, i'))) - if i = i' then 1 else 0) fun _ _ => by by_cases z : i = i' <;> simp [val, one_apply, z]
    by_cases z : i = i' <;> simpa [val, one_apply, z] using this
  · simpa [val] using key 1 fun _ w => (z w).elim

end almost_complex_lattice_automorphic.pade_approximation_main
