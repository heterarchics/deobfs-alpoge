import Proofs.computable_discriminant_bound
import Proofs.torsion_endomorphism_galois

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions Matrix galois_stabilizer_spec NumberField

variable {g k m n : ℕ} {K : field_structure_def}

theorem up_map_injective_on_fin_module : Function.Injective (up : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) m → _) := fun _ _ e =>
  Prod.ext (funext fun i => Fin.ext (Int.natCast_inj.1 (congrFun (congrArg Prod.fst e) i)))
    (funext fun i => Fin.ext (Int.natCast_inj.1 (congrFun (congrArg Prod.snd e) i)))

theorem up_map_divisibility_lift {r s t : ℕ} (s₀ : s ≠ 0) (h : s * r = t) {a : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) t} {x} (e : up a = s • x) :
    ∃ b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r, up b = x := by
  subst h
  have one (u : Fin (s * r)) (z : ℤ) (e : ((u : ℕ) : ℤ) = s • z) : ∃ v : Fin r, ((v : ℕ) : ℤ) = z := by
    have p : (0 : ℤ) < s := Nat.cast_pos.2 s₀.bot_lt
    have q : ((u : ℕ) : ℤ) < s * r := by exact_mod_cast u.2
    rw [nsmul_eq_mul] at e
    lift z to ℕ using nonneg_of_mul_nonneg_right (e ▸ Nat.cast_nonneg _) p
    exact ⟨⟨z, Int.ofNat_lt.1 (lt_of_mul_lt_mul_left (e ▸ q) p.le)⟩, rfl⟩
  choose u hu using fun i => one _ _ (congrFun (congrArg Prod.fst e) i)
  choose v ratio_le_sum_cross using fun i => one _ _ (congrFun (congrArg Prod.snd e) i)
  exact ⟨(u, v), Prod.ext (funext hu) (funext ratio_le_sum_cross)⟩

theorem auxiliary_data_structure_matrix_quadratic_forms.good_hypotheses.chain_factorization [NumberField K] {c : auxiliary_data_structure_matrix_quadratic_forms g k m} (v : c.good_hypotheses K n) :
    ∃ (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) (F : abelian_variety_multiplicative_structure A e g) (Ω : _) (κ : ℂ), c.chamber_condition A ∧
      lattice_matrix_approximation F.exp.ker Ω k ∧ κ ≠ 0 ∧ (∀ l, up l = 0 → ∀ b, relation_data_fast_growing_bounds_algebraic Ω (scaled_y0 b) = κ * e (c.table l b)) ∧
      ∀ r s : ℕ, r ≠ 0 → s * r = 16 * scaled_tower_exponent_bound g k → ∀ γ : stabilizer_of_intermediate_field K, (∀ P : main_structure_unitary_approximation_setup A, r • P = 0 → γ • P = P) ↔
        ∀ l, ∀ a ∈ c.classes, ∀ t, up l = s • (up a + k • t) →
          ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
  obtain ⟨e, Ω, κ, sym_implies, infinite_place_coefficient_data, table⟩ := v.gauss_sum_injective_transfer
  have k₀ := v.ne_zero
  have M₀ : scaled_tower_exponent_bound g k ≠ 0 := by
    unfold scaled_tower_exponent_bound tower_exponent_bound_matrix_quadratic_forms
    positivity
  have := NeZero.mk (show 16 * k * scaled_tower_exponent_bound g k ≠ 0 by positivity)
  obtain ⟨origin, null⟩ := v.zero 0 rfl
  have t₀ : main_result_degree_four (scaled_tower_exponent_bound g k) (up (0 : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * k * scaled_tower_exponent_bound g k))) = 0 :=
    (congrArg _ zero_eq_zero_theta_exponential_symmetry).trans (smul_zero _)
  have hy (b) : matrix_quadratic_forms_2.evaluate_quadratic_form 8 Ω b = κ * e (c.evaluate_quadratic_form b) := by
    obtain ⟨b', q⟩ := exists_scaling_lift (s := 2 * k) (t := 16 * k) (by positivity) (by ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, theta_shift_identity_matrix_quadratic_forms_2 sym_implies, sqrt_eight_lambda_eta, sym_zero_right, zero_add, eq_scaled_up b', q,
      show lattice_span ((2 * k) • up b) = (2 * k) • lattice_span (up b) from map_nsmul (lattice_to_module_homomorphism g) _ _, matrix_quadratic_forms_2.evaluate_quadratic_form, eq_scaled_up]
    simp only [Complex.ofReal_zero, mul_zero, ex_zero, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  have bounds_eq_kappa_e (b) : relation_data_fast_growing_bounds_algebraic Ω (scaled_y0 b) = κ * e (c.table 0 b) := by
    rw [← table, t₀, theta_shift_identity_matrix_quadratic_forms_2 sym_implies, sqrt_eight_lambda_eta, sym_zero_right, zero_add]
    simp only [Complex.ofReal_zero, mul_zero, ex_zero, one_mul]
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := quotient_module_with_exponent_structure sym_implies k₀ (L := c.kahler_span) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.existence_of_interpolating_functions infinite_place_coefficient_data M₀ (dvd_mul_right _ _) (fun b => by
    rw [show matrix_quadratic_forms_2.evaluate_quadratic_form 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ infinite_place_coefficient_data]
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
  have linear_chaining_inequality {r s : ℕ} (r₀ : r ≠ 0) (sr : s * r = 16 * scaled_tower_exponent_bound g k) (l x) (hl : up l = s • x) : ∃ R : main_structure_unitary_approximation_setup A,
      valuation_ring_structure.map A e rfl R = F.exp (T (P ((r : ℝ)⁻¹ • lattice_to_module_homomorphism g x))) ∧ ∀ γ : stabilizer_of_intermediate_field K, γ • R = R ↔
        ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
    have M₁ : (scaled_tower_exponent_bound g k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
    have y := residue_pair l (a := (r : ℝ)⁻¹ • lattice_to_module_homomorphism g x) (by
      rw [main_result_degree_four, hl, show lattice_span (_ • x) = _ • lattice_to_module_homomorphism g x from map_nsmul (lattice_to_module_homomorphism g) _ _]
      match_scalars
      field_simp
      exact_mod_cast sr.symm.trans (mul_comm s r))
    exact (holds_commutation_under_algebra_map _ _ y).imp fun R hR => ⟨hR, fun γ => implies_4 R _ γ ((coord R _ _ hR).2 y)⟩
  have cancel {r : ℕ} (r₀ : r ≠ 0) (x : V (Fin g)) : r • (r : ℝ)⁻¹ • x = x ∧ (r : ℝ)⁻¹ • r • x = x := by
    simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0),
      inv_smul_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0), and_self]
  refine ⟨A, e, F, Ω, κ, ⟨ch, (coord 0 _ 0 (by simp)).2 pred_zero_iff, fun y => ?_⟩,
    ⟨sym_implies, LinearMap.toMatrix' T.toLinearMap, ?_, fun z q => ?_, fun z q => ?_⟩, infinite_place_coefficient_data,
    fun l hl => up_map_injective_on_fin_module (hl.trans rfl : up l = up 0) ▸ bounds_eq_kappa_e,
    fun r s r₀ sr γ => ⟨fun four l a ha t hl => ?_, fun galois_elem_fixes_algebraic Q hQ => ?_⟩⟩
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
  · rw [LinearMap.det_toMatrix']
    exact T.isUnit_det'.ne_zero
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [LinearMap.toMatrix'_mulVec] at q
    obtain ⟨l, rfl⟩ := X.integral a ((mem a).1 ((ker _).1 q))
    exact eigenvalue_membership_char.2 ⟨l, by rw [hP]⟩
  · obtain ⟨l, rfl⟩ := eigenvalue_membership_char.1 q
    rw [LinearMap.toMatrix'_mulVec, ← hP, ← map_nsmul, ← map_nsmul]
    exact (ker _).2 ((mem _).2 (X.exponent l))
  · obtain ⟨R, hR, iff⟩ := linear_chaining_inequality r₀ sr l _ hl
    refine (iff γ).1 (four R (inj ?_))
    rw [map_nsmul, hR, ← map_nsmul, ← map_nsmul, ← map_nsmul, map_zero, (cancel r₀ _).1]
    exact (ker _).2 ((mem _).2 ((QuotientAddGroup.eq_zero_iff _).2
      ⟨_, AddSubgroup.subset_closure ⟨a, ha, t, rfl⟩, rfl⟩))
  · have := NeZero.mk (mul_ne_zero r₀ k₀)
    have all : ∀ l ∈ c.kahler_span, ∃ R : main_structure_unitary_approximation_setup A,
        valuation_ring_structure.map A e rfl R = F.exp (T (P ((r : ℝ)⁻¹ • lattice_to_module_homomorphism g l))) ∧ γ • R = R := fun l hl => by
      induction hl using AddSubgroup.closure_induction with
      | mem _ q =>
        obtain ⟨a, ha, t, rfl⟩ := q
        obtain ⟨x, hr⟩ := subgroup_map (m := r * k) (up a + k • t)
        obtain ⟨u, hu⟩ := hr 0
        rw [show up (0 : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (r * k)) = 0 from rfl, zero_add, zero_add] at hu
        obtain ⟨l, hl⟩ := exists_scaling_lift (s := s) (t := 16 * k * scaled_tower_exponent_bound g k)
          (left_ne_zero_of_mul (sr.trans_ne (by positivity))) (by rw [← mul_assoc, sr]; ring) x
        obtain ⟨R, hR, iff⟩ := linear_chaining_inequality r₀ sr l _ hl
        refine ⟨R, ?_, (iff γ).2 (galois_elem_fixes_algebraic l a ha (t - r • u) ?_)⟩
        · rw [hR, hu, map_add, map_zsmul, smul_add, map_add, map_add, map_add,
            natCast_zsmul, mul_smul, (cancel r₀ _).2,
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
    obtain ⟨l, hl, q⟩ := (QuotientAddGroup.eq_zero_iff _).1 ((mem (r • a)).1 ((ker _).1 (by
      rw [map_nsmul, map_nsmul, map_nsmul, ← ha, ← map_nsmul, hQ, map_zero])))
    obtain ⟨R, hR, hR'⟩ := all l hl
    rwa [show Q = R from inj (by rw [hR, ha, q, (cancel r₀ _).2])]

theorem auxiliary_data_structure_matrix_quadratic_forms.good_hypotheses.three_x_torsion_criterion {K : field_structure_def} [NumberField K] {g k m n : ℕ} {c : auxiliary_data_structure_matrix_quadratic_forms g k m} (v : c.good_hypotheses K n)
    (nine : 9 ∣ k) (bounded_degree_polynomial_representation_height_integrality_etal : ∀ B : proper_integral_group_object_galois_stabilizer_arithmetic K, dim B = g → c.chamber_condition B → has_splitting_condition B) {A : proper_integral_group_object_galois_stabilizer_arithmetic K} (d : c.chamber_condition A)
    (x : 𝓞 K) : c.good_table_structure K ((3 * x : 𝓞 K) : K) ↔
      ∀ (w : rule_entry K) (E : padic_data w), ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1 → ramification_condition_ramification_uniformization A w := by
  obtain ⟨B, e, F, Ω, κ, d', cover, infinite_place_coefficient_data, table, galois_elem_fixes_algebraic⟩ := v.chain_factorization
  have k₀ := v.ne_zero
  obtain ⟨k, rfl⟩ := nine
  have s₀ : 16 * k ≠ 0 := by omega
  have h_arith : 16 * (9 * k) / 9 = 16 * k := by omega
  have e₃ : 16 * (9 * k) / 3 = 3 * (16 * k) := by omega
  have : NeZero (16 * (9 * k) * scaled_tower_exponent_bound g (9 * k)) := ⟨by simp [scaled_tower_exponent_bound, tower_exponent_bound_matrix_quadratic_forms, k₀]⟩
  choose u hu using exists_scaling_lift (g := g) (r := 9) (t := 16 * (9 * k)) s₀ (by ring)
  have rep : residue_pair_def e (fun b => c.table 0 (u b)) (matrix_quadratic_forms_2.evaluate_quadratic_form 9 Ω) := ⟨κ, infinite_place_coefficient_data, funext fun b => by
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    refine .trans (congrArg (relation_data_fast_growing_bounds_algebraic Ω) ?_) (table 0 rfl (u b))
    rw [eq_scaled_up (u b), hu, show lattice_span ((16 * k) • up b) = (16 * k) • lattice_span (up b) from map_nsmul (lattice_to_module_homomorphism g) _ _, eq_scaled_up]
    push_cast
    match_scalars
    field_simp⟩
  have iso (w) : ramification_condition_ramification_uniformization A w ↔ ramification_condition_ramification_uniformization B w := by
    obtain ⟨a, a₀, ha⟩ := d
    obtain ⟨b, b₀, hb⟩ := d'
    exact ⟨(equivalence_preserves_zero_witness b a (fun y => (hb y).trans (ha y).symm) b₀ a₀).predicate_transfer_between_fields,
      (equivalence_preserves_zero_witness a b (fun y => (ha y).trans (hb y).symm) a₀ b₀).predicate_transfer_between_fields⟩
  have good {w : rule_entry K} (E : padic_data w) (h : ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1) := (iso w).trans
    (F.galois_module_characterization_matrix_quadratic_forms k₀ cover rep (bounded_degree_polynomial_representation_height_integrality_etal B F.dim_eq d') fun o =>
      (extension_norm_one_iff_not_in_ideal E _).1 h (w.asIdeal.mul_mem_right x (by simpa [derivation_structure_standard_etale_charts] using o)))
  have three := galois_elem_fixes_algebraic 3 (16 * scaled_tower_exponent_bound g (9 * k) / 3) three_ne_zero
    (Nat.div_mul_cancel ⟨16 * (16 * (3 * k) * tower_exponent_bound_matrix_quadratic_forms g (16 * (9 * k))), by rw [scaled_tower_exponent_bound]; ring⟩)
  have lift {a : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * (9 * k))} {t} (h : up a = (16 * k) • t) : ∃ b, u b = a ∧ up b = t :=
    (up_map_divisibility_lift (r := 9) s₀ (by ring) h).imp fun b q => ⟨up_map_injective_on_fin_module (by rw [hu, q, h]), q⟩
  refine ⟨fun h w E o => (good E o).2 fun E' => ?_, fun h => ?_⟩
  · replace o := (extension_norm_one_iff_not_in_ideal E' _).2 ((extension_norm_one_iff_not_in_ideal E _).1 o)
    refine ⟨fun a b => ?_, fun s f => (three s).2 fun l a ha t q i j => h.fixed l a ha t q i j E'.p E'.e s o f⟩
    obtain ⟨_, ⟨b', ⟨t, q⟩, rfl⟩, z⟩ := h.distance_is_little_o 0 rfl (u a) (u b) ⟨_, h_arith ▸ hu a⟩ ⟨_, h_arith ▸ hu b⟩ E'.p E'.e o
    obtain ⟨b', rfl, q'⟩ := lift (t := up b + 3 • t) (by rw [q, hu, e₃, smul_add, mul_comm 3, mul_smul (16 * k)])
    exact ⟨b', t, q', z⟩
  have key (p : ℕ) [Fact p.Prime] (ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p) (o : ‖ι ((3 * x : 𝓞 K) : K)‖ = 1) :=
    let E : padic_data (galois_stabilizer_arithmetic.padic_norm_roots_of_unity.height_one_ideal (ι.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))) := ⟨p, ι, fun _ => Iff.rfl⟩
    (good E o).1 (h _ E o) E
  refine ⟨?_, fun l a ha t q i j p _ ι s o f => (three s).1 ((key p ι o).2 s f) l a ha t q i j⟩
  rintro l hl a b ⟨s, hs⟩ ⟨t, ht⟩ p _ ι o
  obtain rfl : l = 0 := up_map_injective_on_fin_module hl
  obtain ⟨a, rfl, -⟩ := lift (h_arith ▸ hs)
  obtain ⟨b, rfl, -⟩ := lift (h_arith ▸ ht)
  obtain ⟨b', t', q, z⟩ := (key p ι o).1 a b
  exact ⟨_, ⟨u b', ⟨t', by rw [hu, hu, q, e₃, smul_add, mul_comm 3, mul_smul (16 * k)]⟩, rfl⟩, z⟩

end matrix_quadratic_forms_2
