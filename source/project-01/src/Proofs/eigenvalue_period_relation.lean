import Proofs.lattice_quotient_interpolation
import Proofs.auxiliary_factorization_galois

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions Matrix galois_stabilizer_spec

variable {g k m n : ℕ} {K : field_structure_def}

theorem eigenvalue_membership_char {Ω : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ} :
    z ∈ lattice_from_period_matrix_abelian_variety_classification Ω ↔ ∃ l, affine_transform Ω (lattice_span l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i => (v i : ℂ)) =
      affine_transform Ω (lattice_span (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [affine_transform, lattice_span, cast_to_complex, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, ratio_le_sum_cross⟩ => ⟨_, (e v).symm.trans ratio_le_sum_cross⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

theorem exists_scaling_lift {r s t : ℕ} (s₀ : s ≠ 0) (h : s * r = t) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r) :
    ∃ b' : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) t, up b' = s • up b := by
  let f (x : Fin r) : Fin t := ⟨s * x, h ▸ Nat.mul_lt_mul_of_pos_left x.2 s₀.bot_lt⟩
  exact ⟨(f ∘ b.1, f ∘ b.2), by ext <;> simp [up, f]⟩

namespace auxiliary_data_structure_matrix_quadratic_forms
variable (c : auxiliary_data_structure_matrix_quadratic_forms g k m)

def kahler_span : AddSubgroup ((Fin g → ℤ) × (Fin g → ℤ)) := .closure {x | ∃ a ∈ c.classes, ∃ t, x = up a + k • t}

theorem membership_iff_map_condition (k₀ : k ≠ 0) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * k)) :
    c.class_determinant_divisibility b ↔ integer_symplectic_pairing (c.kahler_span.map (lattice_to_module_homomorphism g)) ((16 : ℝ) • scaled_y0 b) := by
  have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have e (l) : (∃ z : ℤ, sym ((16 : ℝ) • scaled_y0 b) (lattice_to_module_homomorphism g l) = z) ↔ (k : ℤ) ∣ (up b).1 ⬝ᵥ l.2 - (up b).2 ⬝ᵥ l.1 := by
    rw [eq_scaled_up, smul_smul, sym_smul_left_theta_exponential_symmetry, show lattice_to_module_homomorphism g l = lattice_span l from rfl, sym_of_embed_pair_formula,
      show (16 : ℝ) * ((16 * k : ℕ) : ℝ)⁻¹ = (k : ℝ)⁻¹ by push_cast; field_simp]
    exact exists_congr fun z => by rw [inv_mul_eq_iff_eq_mul₀ k₁]; norm_cast
  refine ⟨?_, fun h a ha => (e _).1 (h _ ⟨_, AddSubgroup.subset_closure ⟨a, ha, 0, by simp⟩, rfl⟩)⟩
  rintro h _ ⟨l, hl, rfl⟩
  rw [e]
  induction hl using AddSubgroup.closure_induction with
  | mem _ q =>
    obtain ⟨a, ha, t, rfl⟩ := q
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, dotProduct_add, dotProduct_smul]
    rw [add_sub_add_comm, ← smul_sub, nsmul_eq_mul]
    exact (h a ha).add (dvd_mul_right _ _)
  | zero => simp
  | add _ _ _ _ p q => simpa only [Prod.fst_add, Prod.snd_add, dotProduct_add, add_sub_add_comm] using p.add q
  | neg _ _ p => simpa only [Prod.fst_neg, Prod.snd_neg, dotProduct_neg, neg_sub_neg, dvd_sub_comm] using p

end auxiliary_data_structure_matrix_quadratic_forms

theorem good_implies (good : period_relation_characterization) : main_existence_statement_matrix_quadratic_forms := by
  intro g k m c K _ n hn v
  obtain ⟨e, Ω, κ, sym_implies, infinite_place_coefficient_data, table⟩ := v.gauss_sum_injective_transfer
  have k₀ := v.ne_zero
  have M₀ : scaled_tower_exponent_bound g k ≠ 0 := by
    unfold scaled_tower_exponent_bound tower_exponent_bound_matrix_quadratic_forms
    positivity
  have := NeZero.mk (show 16 * k * scaled_tower_exponent_bound g k ≠ 0 by positivity)
  have := NeZero.mk (show 4 * k ≠ 0 by positivity)
  obtain ⟨origin, null⟩ := v.zero 0 rfl
  have t₀ : main_result_degree_four (scaled_tower_exponent_bound g k) (up (0 : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * k * scaled_tower_exponent_bound g k))) = 0 :=
    (congrArg _ zero_eq_zero_theta_exponential_symmetry).trans (smul_zero _)
  have hy (b) : evaluate_quadratic_form 8 Ω b = κ * e (c.evaluate_quadratic_form b) := by
    obtain ⟨b', q⟩ := exists_scaling_lift (s := 2 * k) (t := 16 * k) (by positivity) (by ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, theta_shift_identity_matrix_quadratic_forms_2 sym_implies, sqrt_eight_lambda_eta, sym_zero_right, zero_add, eq_scaled_up b', q,
      show lattice_span ((2 * k) • up b) = (2 * k) • lattice_span (up b) from map_nsmul (lattice_to_module_homomorphism g) _ _, evaluate_quadratic_form, eq_scaled_up]
    simp only [Complex.ofReal_zero, mul_zero, ex_zero, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := quotient_module_with_exponent_structure sym_implies k₀ (L := c.kahler_span) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.existence_of_interpolating_functions infinite_place_coefficient_data M₀ (dvd_mul_right _ _) (fun b => by
    rw [show evaluate_quadratic_form 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ infinite_place_coefficient_data]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).algHom e.toRatAlgHom) table (v.finite_rank_spanning_set.trans (by
      simp only [c.membership_iff_map_condition k₀, show X.map.ker = _ from QuotientAddGroup.ker_mk' _]))
  obtain ⟨f, Λ, h⟩ := s.period_matrix_implies_approximation
  have cone := @h.kernel_span_characterization _ _ _ _ e _ _ _ _ _ _ s M₀ dvd_rfl _ val _ v.kernel
  have tor := h.tor (e := e) alg
  obtain ⟨P, hP⟩ := sym_implies.lift_equiv_from_images
  have residue_pair (l) {a} (q : 16 • a = main_result_degree_four (scaled_tower_exponent_bound g k) (up l)) : residue_pair_def e (c.value · l) (f (P a)) :=
    (h.value a).imp fun _ r => ⟨r.1, hP ▸ r.2.trans (congrArg _ (funext fun i => q ▸ val i l))⟩
  have pred_zero_iff : residue_pair_def e c.origin (f 0) := by
    simpa only [origin, map_zero] using residue_pair 0 ((smul_zero _).trans t₀.symm)
  have fix (σ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K)) {x} (hx : x ∈ K) : σ.1 (e x) = e x := σ.2 _ ⟨x, hx, rfl⟩
  obtain ⟨A, F, ch, T, ker, holds_commutation_under_algebra_map, coord, implies_4⟩ := auxiliary_function_factorization_matrix_quadratic_forms_2 K h.embeds
    (fun n z n₀ q => (tor.alg z n n₀ q).elim fun a ⟨y, r⟩ =>
      ⟨y, a, left_ne_zero_of_smul (r.symm.trans_ne (tor.ne z)), r⟩)
    fun σ => ⟨pred_zero_iff.elim fun a r => ⟨σ.1 a / a, funext fun i => by
      simp [r.2, fix σ (v.bounded_degree_polynomial_representation_height_integrality_etal.1 i), ← mul_assoc, r.1]⟩, fun z => (cone fun q => tor.ne z (funext fun i =>
        (map_eq_zero σ.1).1 (congrFun q i))).2 fun Q hQ => by
      simpa [fix σ (v.bounded_degree_polynomial_representation_height_integrality_etal.2 Q hQ _)] using
        congrArg σ.1 ((cone (tor.ne z)).1 ⟨z, 1, (one_smul _ _).symm⟩ Q hQ)⟩
  have mem (a) : P a ∈ Λ ↔ X.map a = 0 := hP ▸ h.mem_iff a
  have inj : Function.Injective (valuation_ring_structure.map A (i := algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) e rfl) := axiom_bundle.map_injective_for_fields (lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) e rfl
  have rep (Q : main_structure_unitary_approximation_setup A) : ∃ a, valuation_ring_structure.map A e rfl Q = F.exp (T (P a)) :=
    ((F.schematization_data_2.surj.comp (T.surjective.comp P.surjective)) _).imp fun _ => Eq.symm
  refine ⟨A, (good K A e g F Ω k n c.evaluate_quadratic_form hn k₀ ⟨sym_implies, LinearMap.toMatrix' T.toLinearMap, ?_, fun z q => ?_,
    fun z q => ?_⟩ ⟨κ, infinite_place_coefficient_data, funext hy⟩).2 ⟨v.distance_is_little_o, fun w E γ Q hp hγ hQ => ?_⟩, ch,
    (coord 0 _ 0 (by simp)).2 pred_zero_iff, fun y => ?_⟩
  · rw [LinearMap.det_toMatrix']
    exact T.isUnit_det'.ne_zero
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [LinearMap.toMatrix'_mulVec] at q
    obtain ⟨l, rfl⟩ := X.integral a ((mem a).1 ((ker _).1 q))
    exact eigenvalue_membership_char.2 ⟨l, by rw [hP]⟩
  · obtain ⟨l, rfl⟩ := eigenvalue_membership_char.1 q
    rw [LinearMap.toMatrix'_mulVec, ← hP, ← map_nsmul, ← map_nsmul]
    exact (ker _).2 ((mem _).2 (X.exponent l))
  · have all : ∀ l ∈ c.kahler_span, ∃ R : main_structure_unitary_approximation_setup A,
        valuation_ring_structure.map A e rfl R = F.exp (T (P ((4 : ℝ)⁻¹ • lattice_to_module_homomorphism g l))) ∧ γ • R = R := fun l hl => by
      induction hl using AddSubgroup.closure_induction with
      | mem _ q =>
        obtain ⟨a, ha, t, rfl⟩ := q
        obtain ⟨r, hr⟩ := subgroup_map (m := 4 * k) (up a + k • t)
        obtain ⟨u, hu⟩ := hr 0
        rw [show up (0 : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (4 * k)) = 0 from rfl, zero_add, zero_add] at hu
        obtain ⟨l, hl⟩ := exists_scaling_lift (s := 4 * scaled_tower_exponent_bound g k) (t := 16 * k * scaled_tower_exponent_bound g k) (by positivity)
          (by ring) r
        have M₁ : (scaled_tower_exponent_bound g k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
        have y := residue_pair l (a := (4 : ℝ)⁻¹ • lattice_to_module_homomorphism g (up r)) (by
          rw [main_result_degree_four, hl, show lattice_span (_ • up r) = _ • lattice_to_module_homomorphism g (up r) from map_nsmul (lattice_to_module_homomorphism g) _ _]
          match_scalars
          field_simp
          norm_num)
        obtain ⟨R, hR⟩ := holds_commutation_under_algebra_map _ _ y
        refine ⟨R, ?_, (implies_4 R _ γ ((coord R _ _ hR).2 y)).2 fun i j => v.exists_prime_set_bounding_discriminant l a ha (t - 4 • u) ?_ i j
          E.p E.e γ.1 hp hγ⟩
        · rw [hR, hu, map_add, map_zsmul, smul_add, map_add, map_add, map_add,
            show (4 : ℝ)⁻¹ • ((4 * k : ℕ) : ℤ) • lattice_to_module_homomorphism g u = k • lattice_to_module_homomorphism g u by module,
            (ker _).2 ((mem (k • lattice_to_module_homomorphism g u)).2 (X.exponent u)), add_zero]
        · rw [hl, smul_sub, ← add_sub_assoc, hu]
          module
      | zero => exact ⟨0, by simp, smul_zero _⟩
      | add _ _ _ _ p q =>
        obtain ⟨R, p, p'⟩ := p
        obtain ⟨S, q, q'⟩ := q
        exact ⟨R + S, by simp only [map_add, smul_add, p, q], by rw [smul_add, p', q']⟩
      | neg _ _ p =>
        obtain ⟨R, p, p'⟩ := p
        exact ⟨-R, by simp only [map_neg, smul_neg, p], by rw [smul_neg, p']⟩
    obtain ⟨a, ha⟩ := rep Q
    obtain ⟨l, hl, q⟩ := (QuotientAddGroup.eq_zero_iff _).1 ((mem (4 • a)).1 ((ker _).1 (by
      rw [map_nsmul, map_nsmul, map_nsmul, ← ha, ← map_nsmul, hQ, map_zero])))
    obtain ⟨R, hR, hR'⟩ := all l hl
    rwa [show Q = R from inj (by rw [hR, ha, q, show (4 : ℝ)⁻¹ • 4 • a = a by module])]
  · have ne : e ∘ y ≠ 0 ↔ y ≠ 0 := by simp [funext_iff]
    have triple_from_pair (y₀ : y ≠ 0) : (∃ z, ∃ a : ℂ, e ∘ y = a • f z) ↔ ∀ Q ∈ c.triple_from_pair, ∑ μ, Q μ * ∏ j, y (μ j) = 0 :=
      (cone (ne.2 y₀)).trans (forall₂_congr fun Q _ => by
        simp only [Function.comp_apply, ← map_prod, ← map_mul, ← map_sum, map_eq_zero])
    refine ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, q⟩ => ?_⟩
    · obtain ⟨a, ha⟩ := rep Q
      obtain ⟨b, b₀, r⟩ := (coord Q y _ ha).1 hQ
      have y₀ := ne.1 (right_ne_zero_of_smul (r.symm.trans_ne (tor.ne _)))
      exact ⟨y₀, (triple_from_pair y₀).1 ⟨_, _, (eq_inv_smul_iff₀ b₀).2 r.symm⟩⟩
    · obtain ⟨z, b, r⟩ := (triple_from_pair y₀).2 q
      have b₀ := left_ne_zero_of_smul (r.symm.trans_ne (ne.2 y₀))
      have y : residue_pair_def e y (f z) := ⟨_, inv_ne_zero b₀, (eq_inv_smul_iff₀ b₀).2 r.symm⟩
      exact (holds_commutation_under_algebra_map _ _ y).imp fun R hR => (coord R _ _ hR).2 y

end matrix_quadratic_forms_2
