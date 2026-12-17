import Proofs.periodic_analytic_lattice
import Proofs.digit_extraction_identity
import Proofs.symplectic_pairing_kernel
import Proofs.matrix_factorization_height

section

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Module

theorem coprime_torsion_trivial {G : Type} [AddCommGroup G] {a b : ℕ} (h : a.Coprime b) {x : G}
    (ha : a • x = 0)
    (hb : b • x = 0) : x = 0 :=
  AddMonoid.addOrderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes h
    (addOrderOf_dvd_of_nsmul_eq_zero ha)
    (addOrderOf_dvd_of_nsmul_eq_zero hb))

theorem endomorphism_identity_on_2_power_torsion {G : Type} [AddCommGroup G] (div : ∀ n : ℕ, n ≠ 0 → ∀ P : G, ∃ Q,
    n • Q = P)
    (f : AddMonoid.End G) (four : ∀ P, 4 • P = 0 → f P = P) {k : ℕ} (k₀ : k ≠ 0)
    (h : ∀ (j : ℕ) P, 2 ^ j • P = 0 → (f ^ k) P = P) (j : ℕ) (P : G) (o : 2 ^ j • P = 0) :
      f P = P := by
  obtain ⟨S, rfl⟩ : ∃ S : AddMonoid.End G, f = 1 + 4 * S := by
    choose q hq using div 4 four_ne_zero
    refine ⟨AddMonoidHom.mk' (fun P => f (q P) - q P) fun a b => ?_, AddMonoidHom.ext fun P => ?_⟩
    · have := four (q (a + b) - (q a + q b)) (by rw [smul_sub, smul_add, hq, hq, hq, sub_self])
      rw [map_sub, map_add] at this
      rw [sub_add_sub_comm]
      exact sub_eq_sub_iff_sub_eq_sub.1 this
    · change f P = P + 4 • (f (q P) - q P)
      rw [smul_sub, ← map_nsmul, hq, add_sub_cancel]
  obtain ⟨v, frame_derivative_formula⟩ := hensel_lift_transcendence.sum_pow_one_plus_fourS_two_power (R := AddMonoid.End G) k₀
  obtain ⟨U, hU⟩ := frame_derivative_formula S
  obtain ⟨Q, rfl⟩ := div (2 ^ v) (by positivity) P
  have q := DFunLike.congr_fun (hU ▸ geom_sum_mul (1 + 4 * S) k) Q
  generalize 1 + 4 * S = f at *
  replace q : 2 ^ v • (f Q - Q + 2 • U (f Q - Q)) = 0 :=
    q.trans (sub_eq_zero.2 (h (j + v) Q (by rw [pow_add, mul_smul, o])))
  rw [smul_add, smul_comm, ← map_nsmul U, smul_sub, ← map_nsmul] at q
  have z : 2 ^ j • (f (2 ^ v • Q) - 2 ^ v • Q) = 0 := by
    rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  rw [← sub_eq_zero]
  generalize f (2 ^ v • Q) - 2 ^ v • Q = D at q z
  clear o
  induction j with
  | zero => simpa using z
  | succ j r =>
    refine r ?_
    rw [eq_neg_of_add_eq_zero_left q, smul_neg, smul_smul, ← pow_succ, ← map_nsmul, z, map_zero,
      neg_zero]

theorem ring_aut_finite_order_on_finset (γ : RingAut alg_closure_Q) (Z : Finset alg_closure_Q) :
    ∃ k ≠ 0, ∀ z ∈ Z, (γ ^ k) z = z := by
  choose k k₀ h using fun z : alg_closure_Q => show ∃ k ≠ 0, γ ^ k • z = z by
    have i := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z |>.isIntegral
    obtain ⟨a, b, l, e⟩ :=
      Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => γ ^ n • z) (fun n =>
      Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero i,
        (Polynomial.aeval_algHom_apply (γ ^ n).toRingHom.toRatAlgHom z
        _).trans (by rw [minpoly.aeval, map_zero])⟩) ((minpoly ℚ z).rootSet_finite alg_closure_Q)
    exact ⟨b - a, by omega, smul_left_cancel (γ ^ a) (by
      rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' l.le, e])⟩
  refine ⟨∏ z ∈ Z, k z, Finset.prod_ne_zero_iff.2 fun z _ => k₀ z, fun z m => ?_⟩
  obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem k m
  rw [e, pow_mul]
  exact pow_mem (MulAction.mem_stabilizer_iff.2 (h z)) c

variable {K L M : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField K] [NumberField L] [NumberField M] {A : proper_integral_group_object_etale_derivations_galois_spectrum K}
    {e : alg_closure_Q →+* ℂ} {ε : ℚ → alg_closure_Q}
  {g p : ℕ} {X : shimura_data_gaussian_sum_identities M e ε (Fin g)} {π : rational_pair_type (Fin g) →+ height_one_spectrum_adic A}
    [Fact p.Prime] {ι : alg_closure_Q →+* PadicAlgCl p}

omit [NumberField K] in
theorem galois_action_trivial_mod_p {γ : field_fixing_subgroup K} {l : ℕ} (l₀ : l ≠ 0)
    (h : ∀ (N : ℕ) (P : height_one_spectrum_adic A), ¬ p ∣ N → N • P = 0 → l • (γ • P - P) = 0) (N : ℕ)
      (P : height_one_spectrum_adic A) (n : ¬ p ∣ N)
    (o : N • P = 0) : γ • P = P := by
  have pp : p.Prime := Fact.out
  obtain ⟨s, l, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd l₀ p pp.ne_one
  obtain ⟨Q, rfl⟩ : ∃ Q, l • Q = P :=
    (torsion_surjective_and_cardinality K A l (right_ne_zero_of_mul l₀)).1 P
  refine sub_eq_zero.1 (coprime_torsion_trivial ((pp.coprime_iff_not_dvd.2 n).pow_left s) ?_ ?_)
  · rw [smul_comm γ, ← smul_sub, ← mul_smul]
    exact h (N * l) Q (fun r => (pp.dvd_mul.1 r).elim n q) (by rw [mul_smul, o])
  · rw [smul_sub, smul_comm, o, smul_zero, sub_zero]

theorem existence_of_invariant_structure_matrix_quadratic_forms {ι : Type} [Fintype ι] {n l : ℕ} {W φ} (z : hensel_lift_transcendence.abelian_lift_structure
    (n := Fin n) (ι := ι) X π W φ l) (le : K ≤ L)
    (f : ∀ γ : field_fixing_subgroup L, hensel_lift_transcendence.galois_compatibility_condition_abelian_variety_period_torsor ε π φ (restrict_embedding_to_smaller_subalgebra le γ)) :
      ∃ Y : shimura_data_gaussian_sum_identities L e ε (Fin n), ∀ γ : field_fixing_subgroup L,
      ((∀ (j : ℕ) (P : height_one_spectrum_adic A), 2 ^ j • P = 0 → restrict_embedding_to_smaller_subalgebra le γ • P = P) → ∀ j,
        fixed_by_scalar_annihilator_gaussian_sum_identities Y.Φ γ (2 ^ j)) ∧
        ∀ a : rational_pair_type (Fin n), ∃ a' : rational_pair_type (Fin n), Y.Φ γ a = a' ∧ ∀ i,
          restrict_embedding_to_smaller_subalgebra le γ • π (φ i a) = π (φ i a') := by
  classical
  obtain ⟨c, θ, half_dim_intersection, law⟩ := z.abelian_lift_galois_action
  let w : field_fixing_subgroup L →* AddMonoid.End (height_one_spectrum_adic A) :=
    (DistribMulAction.toAddMonoidEnd (field_fixing_subgroup K) (height_one_spectrum_adic A)).comp (restrict_embedding_to_smaller_subalgebra le)
  let ρ : ι → rational_pair_type (Fin n) →+ height_one_spectrum_adic A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, valuation_bound_submodule, hN⟩ := lattice_scaling_exists a
    obtain ⟨U, -, u⟩ := law _ (f γ) N valuation_bound_submodule
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ integer_lattice_subgroup (Fin n) := z.low
  have up : ∀ a ∈ integer_lattice_subgroup (Fin n), ∀ i, l • ρ i a = 0 :=
    fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ :=
    hensel_lift_transcendence.induced_quotient_representation w ρ (integer_lattice_subgroup (Fin n)) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, monomial_weight⟩ := factor_coprime_power (r := 2) l z.iso.ne
  have fx : ∀ γ : field_fixing_subgroup L, (∀ (j : ℕ) (P : height_one_spectrum_adic A), 2 ^ j • P = 0 →
    restrict_embedding_to_smaller_subalgebra le γ • P = P) →
      ∀ j, fixed_by_scalar_annihilator_gaussian_sum_identities Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (hensel_lift_transcendence.coprime_torsion_vanishing (j := j) hd ?_ (by
      rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := monomial_weight
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have valuation_to_absolute_value_valuation_norm_height_bounds : full_adelic_structure ε θ Φ := by
    refine fixed_point_property_under_torsion half_dim_intersection ⟨fun γ N valuation_bound_submodule => ?_, fun N valuation_bound_submodule => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N valuation_bound_submodule
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : pair_of_fin_functions (Fin n) N × ι =>
        finite_stabilizer_of_point (ρ x.2 (scale_lattice_point_rat x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := lattice_decomposition_exists valuation_bound_submodule hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (restrict_embedding_to_smaller_subalgebra le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.sc_iterate_predicate.galois_fixes_torsion_beyond_modulus.imp fun m hm γ i => fx γ (hm _ i)
  exact ⟨⟨θ, Φ, W, c, valuation_to_absolute_value_valuation_norm_height_bounds, half_dim_intersection⟩, fun γ => ⟨fx γ, fun a => (t γ a).imp fun _ h => ⟨hΦ γ _ _ h, h⟩⟩⟩

theorem galois_trivial_under_2_power_condition (b : hensel_lift_transcendence.is_good_period_map A X π) (t : p ≠ 2)
    (h : ∀ γ : field_fixing_subgroup K, near_identity_mod_p ι 1 γ.1 → ∀ (j : ℕ) (P : height_one_spectrum_adic A),
      2 ^ j • P = 0 → γ • P = P) {γ : field_fixing_subgroup K}
    (f : near_identity_mod_p ι 1 γ.1) : ∀ (N : ℕ) (P : height_one_spectrum_adic A), ¬ p ∣ N → N • P = 0 →
      γ • P = P := by
  obtain ⟨W, φ, l, -, -, z, z₁, -⟩ :=
    hensel_lift_transcendence.matrix_factorization_and_linear_maps_existence (n := Fin (8 * g)) b (Fintype.equivOfCardEq (by simp))
  have house_one_le_one_house_function_and_theta_polynomials : ε (1 / 8) ^ 2 ^ 4 = 1 := e.injective (by
    rw [map_pow, X.half_dim_intersection.ex, map_one, complex_exponential_factor, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, -, spec_map_compat⟩ := discriminant_bound_number_field.root_of_unity_field_extension (K := K) (by norm_num) house_one_le_one_house_function_and_theta_polynomials
  have fin := torsion_kernel_finite torsion_surjective_and_cardinality A (by
    norm_num : 8 ≠ 0)
  obtain ⟨K₂, _, le₂, -, h_spec_map_comp⟩ := discriminant_bound_number_field.galois_fixed_field_existence_discriminant_bound_number_field
    ((DistribMulAction.toAddMonoidEnd (field_fixing_subgroup K) (height_one_spectrum_adic A)).comp (restrict_embedding_to_smaller_subalgebra le₁))
      fin le_rfl
    ((finite_set_stabilizer fin).imp fun S k γ => k (restrict_embedding_to_smaller_subalgebra le₁ γ))
  obtain ⟨Y, hY⟩ := existence_of_invariant_structure_matrix_quadratic_forms z (le₁.trans le₂) fun γ =>
    z₁ _ ⟨(h_spec_map_comp (restrict_embedding_to_smaller_subalgebra le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  let E : height_one_prime_structure (valuation_subring_data_reduced_basis_valuation.height_one_spectrum_ideal_padic_norm_valuation_ideals (ι.comp (algebraMap K alg_closure_Q))) :=
    ⟨p, ι, fun _ => Iff.rfl⟩
  have h₁ := spec_map_compat γ (automorphism_fixes_roots E (fun d =>
    t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
    (Nat.Prime.dvd_of_dvd_pow Fact.out (Int.natCast_dvd_natCast.1 ((E.divisibility_iff_associated _).1 d))))) f
      house_one_le_one_house_function_and_theta_polynomials)
  have h₂ := (h_spec_map_comp ⟨γ.1, h₁⟩).2 (h γ f 3)
  have u (τ : field_fixing_subgroup K₂) (i : near_identity_mod_p ι 1 τ.1) :=
    (hY τ).1 (h (restrict_embedding_to_smaller_subalgebra (le₁.trans le₂) τ) i)
  refine galois_action_trivial_mod_p z.iso.ne fun N P n o => ?_
  obtain ⟨a, rfl⟩ :=
    b.surjective_cover P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, Nat.pos_of_ne_zero fun c =>
    n (c ▸ dvd_zero _), o⟩)
  obtain ⟨x, hx⟩ := z.surjective_cover fun _ => a
  obtain ⟨y, y₁, y₂⟩ := (hY ⟨γ.1, h₂⟩).2 x
  have := z.up _ (QuotientAddGroup.eq_iff_sub_mem.1 (y₁.symm.trans (phi_N_condition_from_coprime Y t (by
    decide) dvd_rfl
    (p_adic_surjectivity_from_powers Y t (by decide) dvd_rfl u)
    (τ := ⟨γ.1, h₂⟩) f (u ⟨γ.1, h₂⟩ f 5) n x ((QuotientAddGroup.eq_zero_iff (N • x)).2
      (z.low _ fun i => by rw [map_nsmul, map_nsmul, hx, o]))))) 0
  rw [map_nsmul, map_sub, map_sub, ← y₂, hx] at this
  exact this

theorem equivalence_galois_trivial_and_4_torsion (b : hensel_lift_transcendence.is_good_period_map A X π) (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0)
    (h_eight_divides_r : 8 ∣ r) :
    (∀ γ : field_fixing_subgroup K, near_identity_mod_p ι 1 γ.1 → ∀ (N : ℕ) (P : height_one_spectrum_adic A), ¬ p ∣ N →
      N • P = 0 → γ • P = P) ↔
      (∀ γ : field_fixing_subgroup K, near_identity_mod_p ι 1 γ.1 → ∀ P : height_one_spectrum_adic A, 4 • P = 0 →
        γ • P = P) ∧
        multivariate_ideal_membership.p_adic_maximal_valuation ι fun c : pair_of_fin_functions (Fin g) r => X.θ (scale_lattice_point_rat c) := by
  have pp : p.Prime := Fact.out
  have odd (j : ℕ) : ¬ p ∣ 2 ^ j :=
    fun d => t ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 (pp.dvd_of_dvd_pow d))
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  refine ⟨fun h => ⟨fun γ f P => h γ f _ P (odd 2),
    p_adic_surjectivity_from_powers X t r₀ h_eight_divides_r fun τ f j y o => ?_⟩,
    fun ⟨four, u⟩ _ => galois_trivial_under_2_power_condition b t fun γ f => ?_⟩
  · obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ p pp.ne_one
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (coprime_torsion_trivial ((pp.coprime_iff_not_dvd.2 (odd j)).pow_left s) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, sub_eq_zero]
      refine b.gal_action_on_points τ (restrict_embedding_to_smaller_subalgebra b.le τ) rfl (p ^ s • a) (p ^ s • a) (h (restrict_embedding_to_smaller_subalgebra b.le τ) f
        (m * 2 ^ j) _ (fun r => (pp.dvd_mul.1 r).elim q (odd j)) ?_)
      rw [← map_nsmul, smul_comm, mul_smul, ← mul_smul]
      exact hm _ ((QuotientAddGroup.eq_zero_iff (2 ^ j • a)).1 o)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  classical
  obtain ⟨S, hS⟩ := X.valuation_to_absolute_value_valuation_norm_height_bounds.cont 32 (by norm_num)
  let β := finBasis ℚ M
  obtain ⟨k, k₀, hk⟩ := ring_aut_finite_order_on_finset γ.1 (S ∪ Finset.univ.image fun i => (β i : alg_closure_Q))
  have mem : ∀ z ∈ M, (γ ^ k).1 z = z :=
    fun z hz => LinearMap.congr_fun (β.ext (f₁ := ((γ ^ k).1.toRingHom.toRatAlgHom.comp
    M.val).toLinearMap) (f₂ := M.val.toLinearMap) fun i => hk _ (by simp)) ⟨z, hz⟩
  have f' : near_identity_mod_p ι 1 (γ ^ k).1 := by
    simpa only [one_pow] using multivariate_ideal_membership.padic_power_composition f k
  refine endomorphism_identity_on_2_power_torsion (fun n z => (torsion_surjective_and_cardinality K A n z).1)
    (DistribMulAction.toAddMonoidEnd _ _ γ) (four γ f) k₀
    fun j P o => ?_
  rw [← map_pow]
  refine galois_action_trivial_mod_p m₀ (fun N P n o => ?_) _ P (odd j) o
  have N₀ : 0 < N := Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _)
  obtain ⟨a', ha'⟩ :=
    b.surjective_cover (γ ^ k • P) (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, by
      rw [smul_comm, o, smul_zero]⟩)
  obtain ⟨a, rfl⟩ := b.surjective_cover P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, o⟩)
  rw [← ha', ← map_sub, ← map_nsmul]
  exact hm _ (QuotientAddGroup.eq_iff_sub_mem.1
    ((b.gal_action_on_points ⟨_, mem⟩ (γ ^ k) rfl a a' ha'.symm).symm.trans
    (phi_N_condition_from_coprime X t r₀ h_eight_divides_r u (τ := ⟨_, mem⟩) f' (hS ⟨_, mem⟩ fun z hz => hk z (by
      simp [hz])) n a
      ((QuotientAddGroup.eq_zero_iff (N • a)).2 (b.ker.1 ((map_nsmul π N a).trans o))))))

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.differentiable_lattice_structure multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

theorem norm_ratio_transfer {I : Type} {p : ℕ} [Fact p.Prime] (ι : alg_closure_Q →+* PadicAlgCl p)
    {e : alg_closure_Q →+* ℂ} {c c' : ℂ}
    {y y' : I → alg_closure_Q} (z : c ≠ 0) (h : ∀ a, c * e (y a) = c' * e (y' a)) {b} (k : y b ≠ 0 ∧
      ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b)‖) :
    y' b ≠ 0 ∧ ∀ a, ‖ι (y' a)‖ ≤ ‖ι (y' b)‖ := by
  refine ⟨fun o => k.1 (by simpa [o, z] using h b), fun a => ?_⟩
  have : y b * y' a = y a * y' b := e.injective (mul_left_cancel₀ z (by
    rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, h, h]
    ring))
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 ((map_ne_zero ι).2 k.1))
  rw [← norm_mul, ← map_mul, this, map_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (k.2 a) (norm_nonneg _)

theorem characterization_via_p_adic_norms {n g : ℕ} {y : pair_of_fin_functions (Fin g) 8 → alg_closure_Q} :
    pairwise_norm_dominance n y ↔ ∀ (p : ℕ) [Fact p.Prime]
    (ι : alg_closure_Q →+* PadicAlgCl p), n < p → ∀ b : pair_of_fin_functions (Fin g) 8, ∃ b',
      (∃ l, 4 • (scale_lattice_point b' - scale_lattice_point b) = cast_integer_to_real_pair l) ∧ y b' ≠ 0 ∧
      ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b')‖ := by
  have one (u v : ℕ) (t : ℤ) : (u : ℤ) = v + 2 • t ↔ 4 • ((u : ℝ) / (8 : ℕ) - v / (8 : ℕ)) = t := by
    rw [← Int.cast_inj (α := ℝ)]
    simp only [nsmul_eq_mul]
    push_cast
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have of_target (b b' : pair_of_fin_functions (Fin g) 8) (t) :
    pair_nat_to_int_cast b' = pair_nat_to_int_cast b + 2 • t ↔
    4 • (scale_lattice_point b' - scale_lattice_point b) = cast_integer_to_real_pair t := by
    simp only [Prod.ext_iff, funext_iff]
    exact and_congr (forall_congr' fun i => one _ _ _) (forall_congr' fun i => one _ _ _)
  refine ⟨fun h p _ ι lt b => ?_, fun h a b p _ ι lt => ?_⟩
  · obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
    obtain ⟨_, ⟨c, ⟨t, q⟩, rfl⟩, z, le⟩ := h a b p ι lt
    exact ⟨c, ⟨t, (of_target b c t).1 q⟩, z, fun a' => (ha a').trans le⟩
  · obtain ⟨c, ⟨t, q⟩, z, le⟩ := h p ι lt b
    exact ⟨_, ⟨c, ⟨t, (of_target b c t).2 q⟩, rfl⟩, z, le a⟩

theorem main_equivalence_prop_holds : main_equivalence_prop := by
  rintro K _ A e g F Ω k n y n₂ k₀ ⟨s, N, N₀, low, up⟩ ⟨κ, infinite_place_coefficient_data, hy⟩
  rw [characterization_via_p_adic_norms]
  obtain ⟨ε, hε⟩ := multivariate_ideal_membership.exists_rational_section e
  obtain ⟨P, hP⟩ := s.hermitian_positive_definite_diagonalization
  let j : phase_space_pair (Fin g) →+ hensel_lift_transcendence.abelian_variety_eval (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ shifted_momentum Ω a) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ :=
    hensel_lift_transcendence.existence_of_shimura_galois_module (A := hensel_lift_transcendence.extract_abelian_variety_from_morphism A) (j := j) ⟨F.dim_eq, s,
    ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact lattice_membership_characterization_differentiable_lattice_structure.2 ⟨_, P.injective (by
        rw [hP]; exact q.symm.trans (hensel_lift_transcendence.polarization_map_from_integer_vector _
          l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := lattice_membership_characterization_differentiable_lattice_structure.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2,
        (hensel_lift_transcendence.polarization_map_from_integer_vector _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.schematization_data.1, F.schematization_data.2, F.schematization_data.3, F.schematization_data.4⟩, N₀, hj⟩ hε
  have point (c : pair_of_fin_functions (Fin g) 8) :
    cast_rat_to_real_pair (scale_lattice_point_rat c) = scale_lattice_point c := by
      ext <;> simp [scale_lattice_point, cast_rat_to_real_pair, scale_lattice_point_rat]
  have value (c) : κ * e (y c) = X.c * e (X.θ (scale_lattice_point_rat c)) :=
    (congrFun hy c).symm.trans (point c ▸ X.half_dim_intersection.coefficient_true_branch (scale_lattice_point_rat c) :)
  have c₀ : X.c ≠ 0 := (gauss_sum_nonvanishing_gaussian_sum_identities X.half_dim_intersection 0).elim fun _ => left_ne_zero_of_mul
  have of_target (c c' : pair_of_fin_functions (Fin g) 8) :
    4 • (scale_lattice_point_rat c' - scale_lattice_point_rat c) ∈ integer_lattice_subgroup _ ↔ ∃ l,
    4 • (scale_lattice_point c' - scale_lattice_point c) = cast_integer_to_real_pair l := by
    rw [lattice_membership_via_embedding,
      show cast_rat_to_real_pair (4 • (scale_lattice_point_rat c' - scale_lattice_point_rat c)) = 4 • (scale_lattice_point
      c' - scale_lattice_point c) by
        ext <;> simp [scale_lattice_point, cast_rat_to_real_pair, scale_lattice_point_rat]]
  refine ⟨fun h => ?_, fun h => ⟨F.dim_eq.le, fun w E lt γ ⟨E', f⟩ m R o => ?_⟩⟩
  · have key (p : ℕ) [Fact p.Prime] (ι : alg_closure_Q →+* PadicAlgCl p) (lt : n < p) :=
      (equivalence_galois_trivial_and_4_torsion (ι := ι) b (by omega) (by decide) dvd_rfl).1 fun γ f m R o =>
        let E : height_one_prime_structure (valuation_subring_data_reduced_basis_valuation.height_one_spectrum_ideal_padic_norm_valuation_ideals (ι.comp (algebraMap K alg_closure_Q))) :=
          ⟨p, ι, fun _ => Iff.rfl⟩
        h.2 _ ⟨p, ι, E.above⟩ lt γ ⟨⟨p, ι, E.above⟩, f⟩ m R fun d =>
          o (Int.natCast_dvd_natCast.1 ((E.divisibility_iff_associated _).1 d))
    exact ⟨fun p _ ι lt c => ((key p ι lt).2 c).imp fun c' q =>
      ⟨(of_target c c').1 q.1, norm_ratio_transfer ι c₀
      (fun a => (value a).symm) q.2⟩, fun w E γ R lt f => (key E.p E.e lt).1 γ f R⟩
  let D : height_one_prime_structure w := ⟨E'.p, E'.e, E'.above⟩
  have eq : E'.p = E.p :=
    (Nat.prime_dvd_prime_iff_eq E'.prime.out E.prime.out).1 (Int.natCast_dvd_natCast.1
    ((D.divisibility_iff_associated _).1 ((height_one_prime_structure.divisibility_iff_associated ⟨E.p, E.e, E.above⟩ _).2 dvd_rfl)))
  replace lt : n < E'.p := lt.trans_eq eq.symm
  exact (equivalence_galois_trivial_and_4_torsion (ι := E'.e) b (by omega) (by
    decide) dvd_rfl).2 ⟨fun γ f R => h.2 w E' γ R lt f, fun c =>
    (h.1 _ E'.e lt c).imp fun c' q =>
      ⟨(of_target c c').2 q.1, norm_ratio_transfer _ infinite_place_coefficient_data value q.2⟩⟩ γ f m R
      fun d => o ((D.divisibility_iff_associated _).2 (Int.natCast_dvd_natCast.2 d))

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : abelian_data g k C Γ}

theorem abelian_data.bracket_scalar_identity {l : phase_space_pair (Fin g)} (hl : X.map l = 0)
    (t : phase_space_pair (Fin g)) :
    gauss_kernel_twist 1 (16 • l) (gauss_kernel_twist 1 t (gauss_sum_shifted X.Ω)) = complex_exponential_factor
      (2 * symplectic_form_gaussian_sum_identities ((16 : ℝ) • t) l) • gauss_kernel_twist 1 t (gauss_sum_shifted X.Ω) := by
  conv_rhs => rw [← (abelian_data.omega_is_modular (X := X)).2 l hl]
  rw [gaussian_integral_composition, gaussian_integral_composition, add_comm,
    bilinear_antisymmetric _ t, pairing_smul_right_matrix_quadratic_forms_2, bilinear_smul_left, smul_smul,
    ← is_additive_to_multiplicative]
  congr 2
  push_cast
  ring

theorem span_membership_property_holds : span_membership_property := by
  classical
  intro g k C _ Γ X F hF
  have key (s : Finset (pair_of_fin_functions (Fin g) (16 * k))) :
    ∀ c : _ → ℂ, F = ∑ b, c b • gauss_kernel_twist 1 (scale_lattice_point b) (gauss_sum_shifted X.Ω) →
      (∀ b ∉ s, c b ≠ 0 → lattice_pairing_integer_def X.map.ker ((16 : ℝ) • scale_lattice_point b)) →
        F ∈ Submodule.span ℂ (Set.range X.torsion_theta_value) := by
    induction s using Finset.induction with
    | empty =>
      refine fun c e hc => e ▸ sum_mem fun b _ => ?_
      rcases eq_or_ne (c b) 0 with h | h
      · simp [h]
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, ite_eq_left (hc b (by simp) h)⟩)
    | insert a s _ ih =>
      intro c e hc
      by_cases ha : lattice_pairing_integer_def X.map.ker ((16 : ℝ) • scale_lattice_point a)
      · exact ih c e fun b hb h => (eq_or_ne b a).elim (· ▸ ha) fun n => hc b (by simp [n, hb]) h
      obtain ⟨l, hl, ne⟩ :
        ∃ l, X.map l = 0 ∧
        1 - complex_exponential_factor (2 * symplectic_form_gaussian_sum_identities ((16 : ℝ) • scale_lattice_point a) l) ≠ 0 := by
        by_contra! h
        refine ha fun l hl =>
          (Complex.exp_eq_one_iff.1 (sub_eq_zero.1 (h l hl)).symm).imp fun n hn => ?_
        exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero
          (show _ * (symplectic_form_gaussian_sum_identities ((16 : ℝ) • scale_lattice_point a) l : ℂ) = _ * (n : ℂ) by
            linear_combination hn)
      refine ih (fun b => (1 - complex_exponential_factor (2 * symplectic_form_gaussian_sum_identities ((16 : ℝ) • scale_lattice_point a) l))⁻¹ *
        (c b *
        (complex_exponential_factor (2 * symplectic_form_gaussian_sum_identities ((16 : ℝ) • scale_lattice_point b) l) - complex_exponential_factor
          (2 * symplectic_form_gaussian_sum_identities ((16 : ℝ) • scale_lattice_point a) l)))) ?_ fun b hb h => hc b ?_ ?_
      · have e' := hF.2 l hl
        conv_lhs at e' => rw [e, translation_sum_compat]
        simp only [translation_smul_compat, abelian_data.bracket_scalar_identity hl] at e'
        simp only [mul_smul, ← Finset.smul_sum, sub_smul, smul_sub, Finset.sum_sub_distrib, e',
          smul_comm (c _) (complex_exponential_factor (2 * symplectic_form_gaussian_sum_identities ((16 : ℝ) • scale_lattice_point a) l)), ← e]
        rw [← smul_sub, eq_inv_smul_iff₀ ne, sub_smul, one_smul]
      · exact fun m => (Finset.mem_insert.1 m).elim (fun n => h (by simp [n])) hb
      · exact fun z => h (by simp [z])
  obtain ⟨c, e⟩ := X.symmetric_implies.decompose_f_as_coset_sum (m := 16 * k) ⟨8 * k, by
    ring⟩ (mul_ne_zero (by norm_num) X.ne_zero) hF.1
    (by simpa using hF.lattice_function_even_multiple.period)
  exact key Finset.univ c e fun b hb => absurd (Finset.mem_univ b) hb

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.discriminant_bound_number_field
namespace matrix_quadratic_forms

open NumberField IntermediateField

variable {L : intermediate_field_Q_galois_scheme_definitions} [NumberField L] {p n : ℕ}

private theorem padic_ring_aut_norm_bound [Fact p.Prime] (h : ¬ (p : ℤ) ∣ discr L)
    (ι : dual_algebraic_closure_Q →+* PadicAlgCl p) {γ : RingAut dual_algebraic_closure_Q}
    {z : dual_algebraic_closure_Q} (hz : z ∈ L) (ne : γ z ≠ z) :
    ∃ i, 1 ≤ ‖ι (γ (RingOfIntegers.basis L i : L) - (RingOfIntegers.basis L i : L))‖ := by
  obtain ⟨y, hy⟩ :=
    valuation_subring_data_reduced_basis_valuation.embedding_separation_under_hypothesis (valuation_subring_data_reduced_basis_valuation.unramified_case_padic_norm_valuation_ideals h)
    (ι.comp ((γ : dual_algebraic_closure_Q →+* dual_algebraic_closure_Q).comp (algebraMap L dual_algebraic_closure_Q)))
    (ι.comp (algebraMap L dual_algebraic_closure_Q)) fun e => ne (ι.injective (RingHom.congr_fun e ⟨z, hz⟩))
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖ι (γ (RingOfIntegers.basis L i : L) - (RingOfIntegers.basis L i : L))‖)
    (have := (RingOfIntegers.basis L).index_nonempty; Finset.univ_nonempty)
  let j := algebraMap (𝓞 L) dual_algebraic_closure_Q
  exact ⟨i, (hy.trans_eq (one_mul _)).trans (valuation_subring_data_reduced_basis_valuation.ring_homomorphism_norm_bound_padic_norm_valuation_ideals
    ((ι.comp ((γ : dual_algebraic_closure_Q →+* dual_algebraic_closure_Q).comp j)).toAddMonoidHom -
    (ι.comp j).toAddMonoidHom) (norm_nonneg _) (fun k => (congrArg norm (map_sub ι _ _)).ge.trans
      (hi k (Finset.mem_univ k))) y)⟩

theorem discr_coprime_equivalence_holds : discr_coprime_equivalence := fun L _ n => by
  refine ⟨fun h p hp hn c => ?_, fun h z hz p hp ι γ hn f => by_contra fun ne => ?_⟩
  · have := Fact.mk hp
    have : NumberField (⊥ : intermediate_field_Q_galois_scheme_definitions) := {}
    refine discriminant_coprime_extension (K := ⊥) (fun c => ?_) (fun w hw γ ⟨E, f⟩ z hz =>
      h z hz E.p E.e γ.1
      (hn.trans_eq ((Nat.prime_dvd_prime_iff_eq E.prime.out hp).1 (Int.natCast_dvd_natCast.1
        ((height_one_prime_structure.divisibility_iff_associated ⟨E.p, E.e, E.above⟩ _).1 hw))).symm) f) (Int.natCast_dvd.1 c)
    rw [discr_eq_discr_of_algEquiv _ (botEquiv ℚ dual_algebraic_closure_Q), discr_rat] at c
    exact hp.not_dvd_one c
  obtain ⟨i, hi⟩ := padic_ring_aut_norm_bound (h p hp.out hn) ι hz ne
  exact hi.not_gt (by
    simpa using f _ (valuation_subring_data_reduced_basis_valuation.norm_integer_embedding_le_one (ι.comp (algebraMap L dual_algebraic_closure_Q)) _))

end matrix_quadratic_forms

end
