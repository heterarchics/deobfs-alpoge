import Proofs.p_adic_field_theta
import Proofs.lattice_subgroup_factorization
import Proofs.abelian_variety_torsion

namespace matrix_quadratic_forms_2

open discriminant_bound_number_field galois_stabilizer_arithmetic axiom_bundle group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix Module lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure

theorem coprime_torsion_free {G : Type} [AddCommGroup G] {a b : ℕ} (h : a.Coprime b) {x : G} (ha : a • x = 0)
    (hb : b • x = 0) : x = 0 :=
  AddMonoid.addOrderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes h (addOrderOf_dvd_of_nsmul_eq_zero ha)
    (addOrderOf_dvd_of_nsmul_eq_zero hb))

theorem divisible_group_endomorphism_fixed_point {G : Type} [AddCommGroup G] (div : ∀ n : ℕ, n ≠ 0 → ∀ P : G, ∃ Q, n • Q = P)
    (f : AddMonoid.End G) (four : ∀ P, 4 • P = 0 → f P = P) {k : ℕ} (k₀ : k ≠ 0)
    (h : ∀ (j : ℕ) P, 2 ^ j • P = 0 → (f ^ k) P = P) (j : ℕ) (P : G) (o : 2 ^ j • P = 0) : f P = P := by
  obtain ⟨S, rfl⟩ : ∃ S : AddMonoid.End G, f = 1 + 4 * S := by
    choose q hq using div 4 four_ne_zero
    refine ⟨AddMonoidHom.mk' (fun P => f (q P) - q P) fun a b => ?_, AddMonoidHom.ext fun P => ?_⟩
    · have := four (q (a + b) - (q a + q b)) (by rw [smul_sub, smul_add, hq, hq, hq, sub_self])
      rw [map_sub, map_add] at this
      rw [sub_add_sub_comm]
      exact sub_eq_sub_iff_sub_eq_sub.1 this
    · change f P = P + 4 • (f (q P) - q P)
      rw [smul_sub, ← map_nsmul, hq, add_sub_cancel]
  obtain ⟨v, ratio_le_sum_cross⟩ := geometric_sum_divisibility.sum_divisible_by_power_of_two (R := AddMonoid.End G) k₀
  obtain ⟨U, hU⟩ := ratio_le_sum_cross S
  obtain ⟨Q, rfl⟩ := div (2 ^ v) (by positivity) P
  have q := DFunLike.congr_fun (hU ▸ geom_sum_mul (1 + 4 * S) k) Q
  generalize 1 + 4 * S = f at *
  replace q : 2 ^ v • (f Q - Q + 2 • U (f Q - Q)) = 0 :=
    q.trans (sub_eq_zero.2 (h (j + v) Q (by rw [pow_add, mul_smul, o])))
  rw [smul_add, smul_comm, ← map_nsmul U, smul_sub, ← map_nsmul] at q
  have z : 2 ^ j • (f (2 ^ v • Q) - 2 ^ v • Q) = 0 := by rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  rw [← sub_eq_zero]
  generalize f (2 ^ v • Q) - 2 ^ v • Q = D at q z
  clear o
  induction j with
  | zero => simpa using z
  | succ j r =>
    refine r ?_
    rw [eq_neg_of_add_eq_zero_left q, smul_neg, smul_smul, ← pow_succ, ← map_nsmul, z, map_zero, neg_zero]

theorem ring_aut_finite_set_periodic (γ : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic) (Z : Finset algebraic_closure_Q_galois_stabilizer_arithmetic) : ∃ k ≠ 0, ∀ z ∈ Z, (γ ^ k) z = z := by
  choose k k₀ h using fun z : algebraic_closure_Q_galois_stabilizer_arithmetic => show ∃ k ≠ 0, γ ^ k • z = z by
    have i := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z |>.isIntegral
    obtain ⟨a, b, l, e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => γ ^ n • z) (fun n =>
      Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero i, (Polynomial.aeval_algHom_apply (γ ^ n).toRingHom.toRatAlgHom z
        _).trans (by rw [minpoly.aeval, map_zero])⟩) ((minpoly ℚ z).rootSet_finite algebraic_closure_Q_galois_stabilizer_arithmetic)
    exact ⟨b - a, by omega, smul_left_cancel (γ ^ a) (by rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' l.le, e])⟩
  refine ⟨∏ z ∈ Z, k z, Finset.prod_ne_zero_iff.2 fun z _ => k₀ z, fun z m => ?_⟩
  obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem k m
  rw [e, pow_mul]
  exact pow_mem (MulAction.mem_stabilizer_iff.2 (h z)) c

variable {K L M : field_structure_def} [NumberField K] [NumberField L] [NumberField M] {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic}
  {g p : ℕ} {X : Ab M e ε (Fin g)} {π : pair_of_rational_vectors (Fin g) →+ main_structure_unitary_approximation_setup A} [Fact p.Prime] {ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p}

omit [NumberField K] in
theorem endomorphism_fixed_point_matrix_quadratic_forms {γ : stabilizer_of_intermediate_field K} {l : ℕ} (l₀ : l ≠ 0)
    (h : ∀ (N : ℕ) (P : main_structure_unitary_approximation_setup A), ¬ p ∣ N → N • P = 0 → l • (γ • P - P) = 0) (N : ℕ) (P : main_structure_unitary_approximation_setup A) (n : ¬ p ∣ N)
    (o : N • P = 0) : γ • P = P := by
  have pp : p.Prime := Fact.out
  obtain ⟨s, l, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd l₀ p pp.ne_one
  obtain ⟨Q, rfl⟩ : ∃ Q, l • Q = P := (vanishing_ideal_cone_geometry.summand_weight K A l (right_ne_zero_of_mul l₀)).1 P
  refine sub_eq_zero.1 (coprime_torsion_free ((pp.coprime_iff_not_dvd.2 n).pow_left s) ?_ ?_)
  · rw [smul_comm γ, ← smul_sub, ← mul_smul]
    exact h (N * l) Q (fun r => (pp.dvd_mul.1 r).elim n q) (by rw [mul_smul, o])
  · rw [smul_sub, smul_comm, o, smul_zero, sub_zero]

theorem extension_galois_descent_data {ι : Type} [Fintype ι] {n l : ℕ} {W φ} (z : good_data_structure_galois_lattice_torsion (n := Fin n) (ι := ι) X π W φ l) (le : K ≤ L)
    (f : ∀ γ : stabilizer_of_intermediate_field L, morphism_data_spectral_diophantine_framework ε π φ (galois_stabilizer_arithmetic.project_x le γ)) : ∃ Y : Ab L e ε (Fin n), ∀ γ : stabilizer_of_intermediate_field L,
      ((∀ (j : ℕ) (P : main_structure_unitary_approximation_setup A), 2 ^ j • P = 0 → galois_stabilizer_arithmetic.project_x le γ • P = P) → ∀ j, phi_power_extension Y.Φ γ (2 ^ j)) ∧
        ∀ a : pair_of_rational_vectors (Fin n), ∃ a' : pair_of_rational_vectors (Fin n), Y.Φ γ a = a' ∧ ∀ i, galois_stabilizer_arithmetic.project_x le γ • π (φ i a) = π (φ i a') := by
  classical
  obtain ⟨c, θ, ex_mem_degree_sum, law⟩ := z.ad_equiv_t_scalar_action
  let w : stabilizer_of_intermediate_field L →* AddMonoid.End (axiom_bundle.main_structure_unitary_approximation_setup A) :=
    (DistribMulAction.toAddMonoidEnd (stabilizer_of_intermediate_field K) (axiom_bundle.main_structure_unitary_approximation_setup A)).comp (galois_stabilizer_arithmetic.project_x le)
  let ρ : ι → pair_of_rational_vectors (Fin n) →+ axiom_bundle.main_structure_unitary_approximation_setup A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, theta_nonvanishing_bound, hN⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
    obtain ⟨U, -, u⟩ := law _ (f γ) N theta_nonvanishing_bound
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 (Fin n) := z.low
  have up : ∀ a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 (Fin n), ∀ i, l • ρ i a = 0 := fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := lift_galois_action_to_quotient w ρ (vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 (Fin n)) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, adjugate_times_eval⟩ := group_action_lifting.T.coprime_power_divisibility.index_var (r := 2) l z.iso.ne
  have fx : ∀ γ : stabilizer_of_intermediate_field L, (∀ (j : ℕ) (P : axiom_bundle.main_structure_unitary_approximation_setup A), 2 ^ j • P = 0 → galois_stabilizer_arithmetic.project_x le γ • P = P) →
      ∀ j, phi_power_extension Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (coprime_scalar_torsion_trivial (j := j) hd ?_ (by rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := adjugate_times_eval
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have to_algebra_object : galois_representation_structure_sigma_decomposition_and_lattice ε θ Φ := by
    refine torsion_implies_finiteness ex_mem_degree_sum ⟨fun γ N theta_nonvanishing_bound => ?_, fun N theta_nonvanishing_bound => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N theta_nonvanishing_bound
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : extended_index_type_sieve_bilinear_intersection_axioms (Fin n) N × ι => lattice_reindexing_linear_maps.lie_algebra_slice_axioms_bundle.finite_stabilizer_of_polynomial (ρ x.2 (project_to_tail x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := vanishing_ideal_cone_geometry.integer_valued_sequences.exists_representative_decomposition theta_nonvanishing_bound hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (galois_stabilizer_arithmetic.project_x le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.sc_iterate_predicate.galois_fixed_matrix_entries.imp fun m hm γ i => fx γ (hm _ i)
  exact ⟨⟨θ, Φ, W, c, to_algebra_object, ex_mem_degree_sum⟩, fun γ => ⟨fx γ, fun a => (t γ a).imp fun _ h => ⟨hΦ γ _ _ h, h⟩⟩⟩

theorem p_odd_torsion_aut_extension (b : abelian_module_periodicity_structure A X π) (t : p ≠ 2)
    (h : ∀ γ : stabilizer_of_intermediate_field K, p_adic_power_condition ι 1 γ.1 → ∀ (j : ℕ) (P : main_structure_unitary_approximation_setup A), 2 ^ j • P = 0 → γ • P = P) {γ : stabilizer_of_intermediate_field K}
    (f : p_adic_power_condition ι 1 γ.1) : ∀ (N : ℕ) (P : main_structure_unitary_approximation_setup A), ¬ p ∣ N → N • P = 0 → γ • P = P := by
  obtain ⟨W, φ, l, -, -, z, z₁, -⟩ := evaluation_of_sl2_at_point (n := Fin (8 * g)) b (Fintype.equivOfCardEq (by simp))
  have house_one_le_one_house_function_and_theta_polynomials : ε (1 / 8) ^ 2 ^ 4 = 1 := e.injective (by
    rw [map_pow, X.ex_mem_degree_sum.ex, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, -, spec_map_compat⟩ := root_of_unity_extension (K := K) (by norm_num) house_one_le_one_house_function_and_theta_polynomials
  have fin := lie_adjugation_intertwining.nsmul_hom_kernel_is_finite vanishing_ideal_cone_geometry.summand_weight A (by norm_num : 8 ≠ 0)
  obtain ⟨K₂, _, le₂, -, h_spec_map_comp⟩ := torsion_extension_criterion
    ((DistribMulAction.toAddMonoidEnd (stabilizer_of_intermediate_field K) (main_structure_unitary_approximation_setup A)).comp (galois_stabilizer_arithmetic.project_x le₁)) fin le_rfl
    ((lie_adjugation_intertwining.finite_set_fixed_point_via_finset fin).imp fun S k γ => k (galois_stabilizer_arithmetic.project_x le₁ γ))
  obtain ⟨Y, hY⟩ := extension_galois_descent_data z (le₁.trans le₂) fun γ =>
    z₁ _ ⟨(h_spec_map_comp (galois_stabilizer_arithmetic.project_x le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  let E : padic_data (padic_norm_roots_of_unity.height_one_ideal (ι.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))) := ⟨p, ι, fun _ => Iff.rfl⟩
  have h₁ := spec_map_compat γ (grid_pair.frobenius_fixed_point_root_unity E (fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
    (Nat.Prime.dvd_of_dvd_pow Fact.out (Int.natCast_dvd_natCast.1 ((E.divisibility_iff_dvd _).1 d))))) f house_one_le_one_house_function_and_theta_polynomials)
  have h₂ := (h_spec_map_comp ⟨γ.1, h₁⟩).2 (h γ f 3)
  have u (τ : stabilizer_of_intermediate_field K₂) (i : p_adic_power_condition ι 1 τ.1) := (hY τ).1 (h (galois_stabilizer_arithmetic.project_x (le₁.trans le₂) τ) i)
  refine endomorphism_fixed_point_matrix_quadratic_forms z.iso.ne fun N P n o => ?_
  obtain ⟨a, rfl⟩ := b.mvpoly_eq_sum_monomials_from_support P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _), o⟩)
  obtain ⟨x, hx⟩ := z.mvpoly_eq_sum_monomials_from_support fun _ => a
  obtain ⟨y, y₁, y₂⟩ := (hY ⟨γ.1, h₂⟩).2 x
  have := z.up _ (QuotientAddGroup.eq_iff_sub_mem.1 (y₁.symm.trans (phi_extension_to_coprime Y t (by decide) dvd_rfl
    (theta_function_existence_from_powers Y t (by decide) dvd_rfl u)
    (τ := ⟨γ.1, h₂⟩) f (u ⟨γ.1, h₂⟩ f 5) n x ((QuotientAddGroup.eq_zero_iff (N • x)).2
      (z.low _ fun i => by rw [map_nsmul, map_nsmul, hx, o]))))) 0
  rw [map_nsmul, map_sub, map_sub, ← y₂, hx] at this
  exact this

theorem p_odd_torsion_fixed_iff_4_torsion (b : abelian_module_periodicity_structure A X π) (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0) (h_eight_divides_r : 8 ∣ r) :
    (∀ γ : stabilizer_of_intermediate_field K, p_adic_power_condition ι 1 γ.1 → ∀ (N : ℕ) (P : main_structure_unitary_approximation_setup A), ¬ p ∣ N → N • P = 0 → γ • P = P) ↔
      (∀ γ : stabilizer_of_intermediate_field K, p_adic_power_condition ι 1 γ.1 → ∀ P : main_structure_unitary_approximation_setup A, 4 • P = 0 → γ • P = P) ∧
        lattice_reindexing_linear_maps.K.full_data_transcendence_bounded_freeness ι fun c : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r => X.θ (project_to_tail c) := by
  have pp : p.Prime := Fact.out
  have odd (j : ℕ) : ¬ p ∣ 2 ^ j := fun d => t ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 (pp.dvd_of_dvd_pow d))
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  refine ⟨fun h => ⟨fun γ f P => h γ f _ P (odd 2), theta_function_existence_from_powers X t r₀ h_eight_divides_r fun τ f j y o => ?_⟩,
    fun ⟨four, u⟩ _ => p_odd_torsion_aut_extension b t fun γ f => ?_⟩
  · obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ p pp.ne_one
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (coprime_torsion_free ((pp.coprime_iff_not_dvd.2 (odd j)).pow_left s) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, sub_eq_zero]
      refine b.implies_4 τ (galois_stabilizer_arithmetic.project_x b.le τ) rfl (p ^ s • a) (p ^ s • a) (h (galois_stabilizer_arithmetic.project_x b.le τ) f (m * 2 ^ j) _ (fun r => (pp.dvd_mul.1 r).elim q (odd j)) ?_)
      rw [← map_nsmul, smul_comm, mul_smul, ← mul_smul]
      exact hm _ ((QuotientAddGroup.eq_zero_iff (2 ^ j • a)).1 o)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  classical
  obtain ⟨S, hS⟩ := X.to_algebra_object.cont 32 (by norm_num)
  let β := finBasis ℚ M
  obtain ⟨k, k₀, hk⟩ := ring_aut_finite_set_periodic γ.1 (S ∪ Finset.univ.image fun i => (β i : algebraic_closure_Q_galois_stabilizer_arithmetic))
  have mem : ∀ z ∈ M, (γ ^ k).1 z = z := fun z hz => LinearMap.congr_fun (β.ext (f₁ := ((γ ^ k).1.toRingHom.toRatAlgHom.comp
    M.val).toLinearMap) (f₂ := M.val.toLinearMap) fun i => hk _ (by simp)) ⟨z, hz⟩
  have f' : p_adic_power_condition ι 1 (γ ^ k).1 := by simpa only [one_pow] using padic_power_coprime f k
  refine divisible_group_endomorphism_fixed_point (fun n z => (vanishing_ideal_cone_geometry.summand_weight K A n z).1) (DistribMulAction.toAddMonoidEnd _ _ γ) (four γ f) k₀
    fun j P o => ?_
  rw [← map_pow]
  refine endomorphism_fixed_point_matrix_quadratic_forms m₀ (fun N P n o => ?_) _ P (odd j) o
  have N₀ : 0 < N := Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _)
  obtain ⟨a', ha'⟩ := b.mvpoly_eq_sum_monomials_from_support (γ ^ k • P) (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, by rw [smul_comm, o, smul_zero]⟩)
  obtain ⟨a, rfl⟩ := b.mvpoly_eq_sum_monomials_from_support P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, o⟩)
  rw [← ha', ← map_sub, ← map_nsmul]
  exact hm _ (QuotientAddGroup.eq_iff_sub_mem.1 ((b.implies_4 ⟨_, mem⟩ (γ ^ k) rfl a a' ha'.symm).symm.trans
    (phi_extension_to_coprime X t r₀ h_eight_divides_r u (τ := ⟨_, mem⟩) f' (hS ⟨_, mem⟩ fun z hz => hk z (by simp [hz])) n a
      ((QuotientAddGroup.eq_zero_iff (N • a)).2 (b.ker.1 ((map_nsmul π N a).trans o))))))

end matrix_quadratic_forms_2
