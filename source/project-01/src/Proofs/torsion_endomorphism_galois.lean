import Proofs.torsion_cover_refinement
import Proofs.torsion_periodic_maximum

namespace matrix_quadratic_forms_2

private theorem torsion_endomorphism_trivial {G : Type} [AddCommGroup G] (U : AddMonoid.End G) {c : ℕ} (h : ¬ 3 ∣ c) {D : G}
    (q : c • D + 3 • U D = 0) (j : ℕ) (z : 3 ^ j • D = 0) : D = 0 := by
  induction j with
  | zero => simpa using z
  | succ j r =>
    refine r (coprime_torsion_free ((Nat.prime_three.coprime_iff_not_dvd.2 h)) ?_ ?_)
    · rw [smul_smul, ← pow_succ', z]
    · rw [smul_comm, eq_neg_of_add_eq_zero_left q, smul_neg, smul_smul, ← pow_succ, ← map_nsmul, z, map_zero,
        neg_zero]

private theorem three_divisible_group_endomorphism_fixed {G : Type} [AddCommGroup G] (div : ∀ P : G, ∃ Q, 3 • Q = P) {k : ℕ}
    (k₀ : k ≠ 0) (S : AddMonoid.End G)
    (h : ∀ (j : ℕ) (P : G), 3 ^ j • P = 0 → ((1 + 3 • S) ^ k : AddMonoid.End G) P = P) (j : ℕ) (P : G)
    (o : 3 ^ j • P = 0) : (3 • S) P = 0 := by
  have z : 3 ^ j • (3 • S) P = 0 := by rw [← map_nsmul, o, map_zero]
  induction k using Nat.strong_induction_on generalizing S j P with | _ k ih => ?_
  by_cases d : 3 ∣ k
  · obtain ⟨k, rfl⟩ := d
    have e : (1 + 3 • S) ^ 3 = 1 + 3 • ((1 + 3 • (S + S * S)) * (3 • S)) := by noncomm_ring
    obtain ⟨Q, rfl⟩ := div P
    have o' : 3 ^ (j + 1) • Q = 0 := by rw [pow_succ, mul_smul, o]
    have q := ih k (by omega) (by omega) _ (fun j P o => by rw [← e, ← pow_mul]; exact h j P o) (j + 1) Q o'
      (by rw [← map_nsmul, o', map_zero])
    refine torsion_endomorphism_trivial (S + S * S) (c := 1) (by norm_num) ?_ j z
    rw [map_nsmul, map_nsmul, smul_comm 1, smul_comm 3 3, ← smul_add, one_smul]
    exact q
  obtain ⟨U, hU⟩ : ∃ U : AddMonoid.End G, (1 + 3 • S) ^ k = 1 + (k • 1 + 3 • U) * (3 • S) := by
    clear ih h d k₀
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k r =>
      obtain ⟨U, hU⟩ := r
      refine ⟨U + S * (k • 1 + 3 • U), ?_⟩
      rw [pow_succ', hU, succ_nsmul 1 k]
      generalize (k • 1 : AddMonoid.End G) = T
      noncomm_ring
  refine torsion_endomorphism_trivial U d ?_ j z
  have q := h j P o
  rw [hU] at q
  exact add_eq_left.1 q

theorem three_divisible_group_endomorphism_identity {G : Type} [AddCommGroup G] (div : ∀ n : ℕ, n ≠ 0 → ∀ P : G, ∃ Q, n • Q = P)
    (f : AddMonoid.End G) (three : ∀ P, 3 • P = 0 → f P = P) {k : ℕ} (k₀ : k ≠ 0)
    (h : ∀ (j : ℕ) P, 3 ^ j • P = 0 → (f ^ k) P = P) (j : ℕ) (P : G) (o : 3 ^ j • P = 0) : f P = P := by
  obtain ⟨S, rfl⟩ : ∃ S : AddMonoid.End G, f = 1 + 3 • S := by
    choose q hq using div 3 three_ne_zero
    refine ⟨AddMonoidHom.mk' (fun P => f (q P) - q P) fun a b => ?_, AddMonoidHom.ext fun P => ?_⟩
    · have := three (q (a + b) - (q a + q b)) (by rw [smul_sub, smul_add, hq, hq, hq, sub_self])
      rw [map_sub, map_add] at this
      rw [sub_add_sub_comm]
      exact sub_eq_sub_iff_sub_eq_sub.1 this
    · change f P = P + 3 • (f (q P) - q P)
      rw [smul_sub, ← map_nsmul, hq, add_sub_cancel]
  exact add_eq_left.2 (three_divisible_group_endomorphism_fixed (div 3 three_ne_zero) k₀ S h j P o)

section Model

open discriminant_bound_number_field galois_stabilizer_arithmetic axiom_bundle group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix Module lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure

theorem padic_norm_dominance_condition.padic_dependence_transfer {g p : ℕ} [Fact p.Prime] {ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {c c' : ℂ}
    {y y' : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 9 → algebraic_closure_Q_galois_stabilizer_arithmetic} (z : c ≠ 0) (h : ∀ a, c * e (y a) = c' * e (y' a)) (r : padic_norm_dominance_condition ι y) :
    padic_norm_dominance_condition ι y' := by
  intro a b
  obtain ⟨a₀, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
  obtain ⟨b', t, q, ne, le⟩ := r a₀ b
  obtain ⟨ne', le'⟩ := p_adic_norm_max_preserved_under_scaling ι z h ⟨ne, fun a => (ha a).trans le⟩
  exact ⟨b', t, q, ne', le' a⟩

variable {K M : field_structure_def} [NumberField K] [NumberField M] {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic}
  {g p : ℕ} {X : Ab M e ε (Fin g)} {π : pair_of_rational_vectors (Fin g) →+ main_structure_unitary_approximation_setup A} [Fact p.Prime] {ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p}

omit [NumberField K] in
theorem galois_action_torsion_equivalence (b : abelian_module_periodicity_structure A X π) (t : p ≠ 3)
    (all : (∀ γ : stabilizer_of_intermediate_field K, p_adic_power_condition ι 1 γ.1 → ∀ (j : ℕ) (P : main_structure_unitary_approximation_setup A), 3 ^ j • P = 0 → γ • P = P) →
      ∀ γ : stabilizer_of_intermediate_field K, p_adic_power_condition ι 1 γ.1 → ∀ (N : ℕ) (P : main_structure_unitary_approximation_setup A), ¬ p ∣ N → N • P = 0 → γ • P = P) :
    (∀ γ : stabilizer_of_intermediate_field K, p_adic_power_condition ι 1 γ.1 → ∀ (N : ℕ) (P : main_structure_unitary_approximation_setup A), ¬ p ∣ N → N • P = 0 → γ • P = P) ↔
      (∀ γ : stabilizer_of_intermediate_field K, p_adic_power_condition ι 1 γ.1 → ∀ P : main_structure_unitary_approximation_setup A, 3 • P = 0 → γ • P = P) ∧ ∃ a₀, padic_max_norm_attainment ι X.θ a₀ := by
  have pp : p.Prime := Fact.out
  have odd (j : ℕ) : ¬ p ∣ 3 ^ j := fun d =>
    t ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).1 (pp.dvd_of_dvd_pow d))
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  refine ⟨fun h => ⟨fun γ f P => h γ f _ P (odd 1),
    (place_approximation_exp_bound t fun τ f j y o => ?_).imp fun _ k => k.2⟩, fun ⟨three, a₀, u⟩ => all fun γ f => ?_⟩
  · obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ p pp.ne_one
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (coprime_torsion_free ((pp.coprime_iff_not_dvd.2 (odd j)).pow_left s) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, sub_eq_zero]
      refine b.implies_4 τ (galois_stabilizer_arithmetic.project_x b.le τ) rfl (p ^ s • a) (p ^ s • a)
        (h (galois_stabilizer_arithmetic.project_x b.le τ) f (m * 3 ^ j) _ (fun r => (pp.dvd_mul.1 r).elim q (odd j)) ?_)
      rw [← map_nsmul, smul_comm, mul_smul, ← mul_smul]
      exact hm _ ((QuotientAddGroup.eq_zero_iff (3 ^ j • a)).1 o)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  classical
  obtain ⟨S, hS⟩ := X.to_algebra_object.cont 162 (by norm_num)
  let β := finBasis ℚ M
  obtain ⟨k, k₀, hk⟩ := ring_aut_finite_set_periodic γ.1 (S ∪ Finset.univ.image fun i => (β i : algebraic_closure_Q_galois_stabilizer_arithmetic))
  have mem : ∀ z ∈ M, (γ ^ k).1 z = z := fun z hz => LinearMap.congr_fun (β.ext (f₁ := ((γ ^ k).1.toRingHom.toRatAlgHom.comp
    M.val).toLinearMap) (f₂ := M.val.toLinearMap) fun i => hk _ (by simp)) ⟨z, hz⟩
  have f' : p_adic_power_condition ι 1 (γ ^ k).1 := by simpa only [one_pow] using padic_power_coprime f k
  refine three_divisible_group_endomorphism_identity (fun n z => (vanishing_ideal_cone_geometry.summand_weight K A n z).1) (DistribMulAction.toAddMonoidEnd _ _ γ)
    (three γ f) k₀ fun j P o => ?_
  rw [← map_pow]
  refine endomorphism_fixed_point_matrix_quadratic_forms m₀ (fun N P n o => ?_) _ P (odd j) o
  have N₀ : 0 < N := Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _)
  obtain ⟨a', ha'⟩ := b.mvpoly_eq_sum_monomials_from_support (γ ^ k • P) (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, by rw [smul_comm, o, smul_zero]⟩)
  obtain ⟨a, rfl⟩ := b.mvpoly_eq_sum_monomials_from_support P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, o⟩)
  rw [← ha', ← map_sub, ← map_nsmul]
  exact hm _ (QuotientAddGroup.eq_iff_sub_mem.1 ((b.implies_4 ⟨_, mem⟩ (γ ^ k) rfl a a' ha'.symm).symm.trans
    (u.phi_power_extension t (τ := ⟨_, mem⟩) f' (hS ⟨_, mem⟩ fun z hz => hk z (by simp [hz])) n a
      ((QuotientAddGroup.eq_zero_iff (N • a)).2 (b.ker.1 ((map_nsmul π N a).trans o))))))

end Model

open galois_stabilizer_spec ring_automorphism_lifting.K

variable {K : field_structure_def} [NumberField K] {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g k : ℕ}

theorem abelian_variety_multiplicative_structure.galois_module_characterization_matrix_quadratic_forms (F : abelian_variety_multiplicative_structure A e g) {Ω} {y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 9 → algebraic_closure_Q_galois_stabilizer_arithmetic} (k₀ : k ≠ 0)
    (cover : lattice_matrix_approximation F.exp.ker Ω k) (rep : residue_pair_def e y (evaluate_quadratic_form 9 Ω)) (bounded_degree_polynomial_representation_height_integrality_etal : has_splitting_condition A) {w : rule_entry K}
    (t : ¬ derivation_structure_standard_etale_charts w 3) : ramification_condition_ramification_uniformization A w ↔ ∀ E : padic_data w, padic_norm_dominance_condition E.e y ∧ ∀ s : stabilizer_of_intermediate_field K, p_adic_power_condition E.e 1 s.1 →
      ∀ P : main_structure_unitary_approximation_setup A, 3 • P = 0 → s • P = P := by
  obtain ⟨s, N, N₀, low, up⟩ := cover
  obtain ⟨κ, infinite_place_coefficient_data, hy⟩ := rep
  obtain ⟨_, Y, hY⟩ := bounded_degree_polynomial_representation_height_integrality_etal e g F
  obtain ⟨ε, hε⟩ := lattice_reindexing_linear_maps.K.exists_rational_lift_of_complex_ex e
  obtain ⟨P, hP⟩ := s.lift_equiv_from_images
  let j : V (Fin g) →+ lattice_reindexing_linear_maps.finite_cover_structure.low_rank_decomposition_circuit_complexity_encoding_3 (lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N.mulVec (affine_transform Ω a)) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ :=
    lattice_reindexing_linear_maps.finite_cover_structure.existence_of_number_field_model (A := lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) (j := j) ⟨F.dim_eq, s, ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact group_action_lifting.T.mem_lattice_iff_exists_index.2 ⟨_, P.injective (by
        rw [hP]; exact q.symm.trans (lattice_reindexing_linear_maps.finite_cover_structure.matrix_column_identity_galois_lattice_torsion _ l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := group_action_lifting.T.mem_lattice_iff_exists_index.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2, (lattice_reindexing_linear_maps.finite_cover_structure.matrix_column_identity_galois_lattice_torsion _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.schematization_data_2.1, F.schematization_data_2.2, F.schematization_data_2.3, F.schematization_data_2.4⟩, N₀, hj⟩ hε
  have point (c : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 9) : vanishing_ideal_cone_geometry.replace_form (vanishing_ideal_cone_geometry.project_to_tail c) = scaled_y0 c := by ext <;> simp [scaled_y0, vanishing_ideal_cone_geometry.replace_form, vanishing_ideal_cone_geometry.project_to_tail]
  have value (c) : κ * e (y c) = X.c * e (X.θ (vanishing_ideal_cone_geometry.project_to_tail c)) :=
    (congrFun hy c).symm.trans (point c ▸ X.ex_mem_degree_sum.coefficient_true_branch (vanishing_ideal_cone_geometry.project_to_tail c) :)
  have c₀ : X.c ≠ 0 := (generic_point_structure.nonvanishing_bilinear_form X.ex_mem_degree_sum 0).elim fun _ => left_ne_zero_of_mul
  have adjugate_times_eval (E : padic_data w) (m : ℕ) : derivation_structure_standard_etale_charts w m ↔ E.p ∣ m :=
    (axiom_bundle.padic_data.divisibility_iff_dvd ⟨E.p, E.e, E.above⟩ _).trans Int.natCast_dvd_natCast
  have ne (E : padic_data w) : E.p ≠ 3 := fun q => t ((adjugate_times_eval E 3).2 q.dvd)
  have key (E : padic_data w) := galois_action_torsion_equivalence (ι := E.e) b (ne E) fun h γ f N P n o =>
    hY.galois_fixed_by_coprime_torsion (ne E) h f n o
  refine ⟨fun h E => ?_, fun h γ ⟨E, f⟩ m R o => (key E).2 ⟨(h E).2, (theta_existence_iff (ne E)).2
    ((h E).1.padic_dependence_transfer infinite_place_coefficient_data value)⟩ γ f m R fun d => o ((adjugate_times_eval E m).2 d)⟩
  obtain ⟨three, argmax_index⟩ := (key E).1 fun γ f m R o => h γ ⟨E, f⟩ m R fun d => o ((adjugate_times_eval E m).1 d)
  exact ⟨((theta_existence_iff (ne E)).1 argmax_index).padic_dependence_transfer c₀ fun a => (value a).symm, three⟩

end matrix_quadratic_forms_2
