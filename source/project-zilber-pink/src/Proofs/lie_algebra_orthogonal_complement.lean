import Proofs.simple_lie_realization
import Proofs.frobenius_pairing_orthogonality

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.R
open Matrix Complex Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.E almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding
open matrix_determinant_diophantine_approximation (map_ofReal_formula)

theorem nilpotent_index_existence {ι M : Type} [Fintype ι] [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M] (φ : (ι → ℚ) →ₗ[ℚ] End ℚ M)
    (h : ∀ c b, φ c (φ c b) = 0 → φ c b = 0) : ∃ c : ι → ℕ, (∀ i, c i ≤ finrank ℚ M) ∧
      ∀ a, (∀ b, φ a (φ (c ·) b) = φ (c ·) (φ a b)) → ∀ b, φ (c ·) b = 0 → φ a b = 0 := by
  classical
  have k : ∀ c, finrank ℚ (LinearMap.ker (φ c)) = (φ c).charpoly.natTrailingDegree := fun c => by
    have : ∀ (j : ℕ) b, (φ c ^ j) b = 0 → φ c b = 0 := fun j => Nat.rec (fun b (u : b = 0) => by rw [u, map_zero])
      (fun j ih b u => h c b (ih _ ((LinearMap.congr_fun (pow_succ _ j) b).symm.trans u))) j
    rw [← LinearMap.finrank_maxGenEigenspace_zero_eq, show (φ c).maxGenEigenspace 0 = LinearMap.ker (φ c) from Submodule.ext fun b => by
      simp only [End.mem_maxGenEigenspace, zero_smul, sub_zero]
      exact ⟨fun ⟨j, u⟩ => this j b u, fun u => ⟨1, u⟩⟩]
  obtain ⟨c, c1, c2⟩ : ∃ c : ι → ℕ, (∀ i, c i ≤ finrank ℚ M) ∧ φ.IsNilRegular (c ·) := by
    by_contra! z
    refine φ.polyCharpoly_coeff_nilRank_ne_zero (Pi.basisFun ℚ ι) (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _
      (fun _ => (Finset.range (finrank ℚ M + 1)).image Nat.cast) (fun i => ?_) fun x u => ?_)
    · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      exact Nat.lt_succ_of_le ((MvPolynomial.degreeOf_le_totalDegree _ i).trans ((φ.polyCharpoly_coeff_isHomogeneous _ _ _
        (Nat.add_sub_cancel' φ.nilRank_le_finrank)).totalDegree_le.trans (Nat.sub_le _ _)))
    · choose c c1 c2 using fun i => Finset.mem_image.1 (u i)
      obtain rfl := funext c2
      exact (φ.polyCharpoly_coeff_eval (Pi.basisFun ℚ ι) _ _).trans (not_not.1 (z c fun i =>
        Nat.le_of_lt_succ (Finset.mem_range.1 (c1 i))))
  refine ⟨c, c1, fun a u => ?_⟩
  generalize (fun i => (c i : ℚ)) = t at c2 u
  obtain ⟨g, g1⟩ := ((φ t).domRestrict (LinearMap.range (φ t))).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2
    fun ⟨_, b, rfl⟩ v => Subtype.ext (h t b v))
  obtain ⟨μ, m⟩ := (End.finite_hasEigenvalue (g.comp ((φ a).domRestrict _))).exists_notMem
  have e : ∀ b, b ∈ LinearMap.ker (φ (a - μ • t)) ↔ φ a b = μ • φ t b := fun b => by simp [sub_eq_zero]
  have l : LinearMap.ker (φ (a - μ • t)) ≤ LinearMap.ker (φ t) := fun b v => by_contra fun d => m
    (End.hasEigenvalue_of_hasEigenvector (x := ⟨_, b, rfl⟩) ⟨End.mem_eigenspace_iff.2 (show g (φ a (φ t b)) = _ by
      rw [u, (e b).1 v, map_smul, map_smul]; exact congrArg _ (LinearMap.congr_fun g1 ⟨_, b, rfl⟩)),
        fun z => d (congrArg Subtype.val z)⟩)
  refine fun b v => ((e b).1 ((Submodule.eq_of_le_of_finrank_le l ?_).ge v)).trans (by rw [v, smul_zero])
  rw [k, k, (φ.isNilRegular_iff_natTrailingDegree_charpoly_eq_nilRank t).1 c2]
  exact φ.nilRank_le_natTrailingDegree_charpoly _

variable {D : data_bundle_almost_complex_lattice_automorphic} {U V W 𝔱 : nat_le_mul_class D.n} {x y : vec_2 D.n ℝ} {e : sq_matrix D.n ℂ}
theorem lift_membership_iff {a : vec_2 D.n ℚ} : rational_to_complex_matrix_embedding D.n a ∈ cons_bit W ↔ a ∈ W := ⟨fun h => coe_mem_real_span_iff.1 (toR_mem_span_toR.2 fun φ => by
  rw [embedding_equals_composition_map] at h; exact lie_algebra_galois_descent.1 h (φ.comp (reCLM.toLinearMap.restrictScalars ℚ))), set_Q_membership⟩
theorem bound_two_a (h : x ∈ D.X) {a : vec_2 D.n ℚ} (u : spectral_sl2_analytic D x a) {z} (k : commutator_x D.L (rational_to_complex_matrix_embedding D.n a) (commutator_x D.L (rational_to_complex_matrix_embedding D.n a) z) = 0) :
    commutator_x D.L (rational_to_complex_matrix_embedding D.n a) z = 0 := by
  rw [embedding_equals_composition_map] at k ⊢
  exact (ad_L_anticommutes_with (l := 0) (bounded_lattice_approximation.mem_limit_set_implies_in_domain h) u).2 k
theorem gen {ι : Type} [Fintype ι] (h : x ∈ D.X) {s : ι → vec_2 D.n ℚ} (o : Submodule.span ℚ (Set.range s) = W) (k : ∀ a ∈ W, spectral_sl2_analytic D x a) :
    ∃ c : ι → ℕ, (∀ i, c i ≤ D.n) ∧ ∀ t, t = ∑ i, (c i : ℚ) • s i → t ∈ W ∧ ∀ a ∈ W, ad D.L ℚ a *ᵥ t = 0 →
      ∀ b, ad D.L ℚ t *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0 := by
  have m : ∀ a, a ∈ W ↔ ∃ c : ι → ℚ, ∑ i, c i • s i = a := fun a => o ▸ Submodule.mem_span_range_iff_exists_fun ℚ
  obtain ⟨c, c1, c2⟩ := nilpotent_index_existence (toLin'.toLinearMap ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℚ ∘ₗ Fintype.linearCombination ℚ s) fun c b
    (u : ad D.L ℚ (∑ i, c i • s i) *ᵥ ad D.L ℚ (∑ i, c i • s i) *ᵥ b = 0) => (lift_membership_iff (W := ⊥)).1 (Set.mem_of_eq_of_mem
      ((ad_product_commutes_with_embedding _ b).trans (bound_two_a h (k _ ((m _).2 ⟨c, rfl⟩)) (by rw [commutator_x, commutator_x, ← ad_product_commutes_with_embedding, ← ad_product_commutes_with_embedding, u, map_zero]))) (zero_mem (cons_bit ⊥)))
  refine ⟨c, by simpa using c1, fun t e => ⟨(m t).2 ⟨_, e.symm⟩, fun a u v => ?_⟩⟩
  obtain ⟨a, rfl⟩ := (m a).1 u
  subst e
  exact c2 a fun b => (twisted_discriminant (∑ i, a i • s i) (∑ i, (c i : ℚ) • s i) b).trans (by rw [v, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, zero_add]; rfl)
theorem order_reversal (h : U ≤ D.exists_commute V) : V ≤ D.exists_commute U := fun a u => mem_iff_ad_zero.2 fun b v => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, mem_iff_ad_zero.1 (h v) a u, neg_zero]
theorem intermediate_submodule_existence (l : W ≤ V) (c : W ≤ D.exists_commute W) : ∃ 𝔱, W ≤ 𝔱 ∧ 𝔱 ≤ V ∧ 𝔱 ≤ D.exists_commute 𝔱 ∧ V ⊓ D.exists_commute 𝔱 ≤ 𝔱 := by
  obtain ⟨𝔱, a, m⟩ := exists_maximal_ge_of_wellFoundedGT (fun A => A ≤ V ∧ A ≤ D.exists_commute A) W ⟨l, c⟩
  refine ⟨𝔱, a, m.1.1, m.1.2, fun z u => ?_⟩
  have k := (Submodule.span_singleton_le_iff_mem z _).2 u.2
  exact m.2 (y := 𝔱 ⊔ .span ℚ {z}) ⟨sup_le m.1.1 ((Submodule.span_singleton_le_iff_mem z _).2 u.1), sup_le (order_reversal (sup_le m.1.2 k))
    (order_reversal (sup_le (order_reversal k) ((Submodule.span_singleton_le_iff_mem z _).2 (p_adic_density_averaging.span_orthogonality_characterization.2 (ad_self_zero z)))))⟩ le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z))
theorem orthogonal_antitone (l : U ≤ V) : cons_bit U ≤ cons_bit V := span_le_iff.2 fun _ u => set_Q_membership (l u)
theorem joint_ker_compatible_with_derivation {z} : z ∈ cons_bit (D.exists_commute W) ↔ ∀ t ∈ W, commutator_x D.L (rational_to_complex_matrix_embedding D.n t) z = 0 := lie_algebra_galois_descent.trans ⟨fun k t u => funext fun i =>
  (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun ((ad_rational_lift t ▸ linear_map_commutes_matrix_vec φ _ z :).trans (mem_iff_ad_zero.1 (k φ) t u)) i,
  fun k φ => mem_iff_ad_zero.2 fun t u => by rw [← linear_map_commutes_matrix_vec, ← ad_rational_lift, show _ *ᵥ z = 0 from k t u]; exact funext fun _ => φ.map_zero⟩
theorem matrix_entry_bound_conjTranspose (h : x ∈ D.X) (m : x ∈ real_span_lie 𝔱) (h1 : ∀ t ∈ 𝔱, ∀ b ∈ W, ad D.L ℚ t *ᵥ b ∈ W) (h2 : 𝔱 ≤ D.exists_commute 𝔱) (h3 : W ⊓ D.exists_commute 𝔱 ≤ 𝔱) :
    partition_data D.L (cons_bit W) (cons_bit 𝔱) :=
  ⟨fun t u => ⟨bracket_span_closure h1 t u, fun _ v => bilinear_on_spans (S := ⊥) (joint_ker_compatible_with_derivation.1 (orthogonal_antitone h2 v)) t u⟩, fun _ u k => orthogonal_antitone h3 (complex_span_inf.ge
    ⟨u, joint_ker_compatible_with_derivation.2 fun t v => bound_two_a h (mem_span_iff_ad_zero.1 (coe_mem_real_span (h2 v)) x m) (k _ (set_Q_membership v))⟩)⟩
theorem top_inf_le_t_implies_span_membership (h : x ∈ D.X) (m : x ∈ real_span_lie 𝔱) (h2 : 𝔱 ≤ D.exists_commute 𝔱) (h3 : ⊤ ⊓ D.exists_commute 𝔱 ≤ 𝔱) : partition_data D.L ⊤ (cons_bit 𝔱) :=
  (eq_top_iff.2 fun x _ => Top.U.element_in_span_top x : cons_bit (⊤ : nat_le_mul_class D.n) = ⊤) ▸ matrix_entry_bound_conjTranspose h m (fun _ _ _ _ => trivial) h2 h3
theorem submodule_span_contains_image {X : sq_matrix D.n ℂ} (h : X ∈ compose_single D.L ℂ) : X ∈ Submodule.span ℂ (map_ofReal_formula '' almost_complex_lattice_automorphic.W.commutant_of_lie_element D) := by
  let r := fun (K : Type) [Field K] => (⟨⟨fun v => of fun i j => v (finProdFinEquiv (i, j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩ :
    vec_2 (D.n * D.n) K →ₗ[K] sq_matrix D.n K)
  obtain ⟨v, rfl⟩ : ∃ v, r ℂ v = X := ⟨fun k => X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2, Matrix.ext fun i j =>
    congrArg (fun p : _ × _ => X p.1 p.2) (finProdFinEquiv.symm_apply_apply (i, j))⟩
  refine (span_le_iff (W := (compose_single D.L ℚ).toSubmodule.comap (r ℚ)) (S := (Submodule.span ℂ (map_ofReal_formula '' almost_complex_lattice_automorphic.W.commutant_of_lie_element D)).comap (r ℂ))).2
    (fun a u => Submodule.subset_span ⟨r ℚ a, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 u, rfl⟩) (lie_algebra_galois_descent.2 fun φ => show (r ℂ v).map φ ∈ compose_single D.L ℚ from ?_)
  generalize r ℂ v = X at h
  exact mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 fun a => Matrix.ext fun i j => by
    simpa only [ad_rational_lift, mul_apply, map_apply, map_sum, mul_comm (X _ _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm (φ _)]
      using congrArg φ (congrFun₂ (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 h (rational_to_complex_matrix_embedding D.n a)) i j)
theorem unit_sum_mod_p (s : bounded_sum_inductive D.L (cons_bit (closure_transfer_across_spans D U))) (h : idempotent_projection_properties D.L (cons_bit (closure_transfer_across_spans D U)) e) : ∃ ε, idempotent_projection_properties D.L ⊤ ε ∧ ε * e = e ∧
    ε ∈ Submodule.span ℂ (map_ofReal_formula '' almost_complex_lattice_automorphic.W.commutant_of_lie_element D) ∧ ∀ ω ∈ almost_complex_lattice_automorphic.W.commutant_of_lie_element D, ∃ z : ℂ, ε * map_ofReal_formula ω = z • ε := by
  obtain ⟨T, -, t1, t2⟩ := s.top.c_vertex_element
  obtain ⟨x, x1, c0_prime_bound⟩ := h.ex
  obtain ⟨ε, u, d⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((t2 x trivial).trans_ne c0_prime_bound)
  have f := (t1 ε).1 u
  have c : ε ∈ compose_single D.L ℂ := mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 fun a => ext_iff_mulVec.2 fun b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]; exact f.special_perm_commutes_with_product s.top (fun _ _ => trivial) b
  obtain ⟨z, k, -⟩ := h.exists_commute s c fun a v => (Submodule.span_le (p := (cons_bit (closure_transfer_across_spans D U)).comap ((mulVecBilin ℂ ℂ).flip a))).2
    (Set.image_subset_iff.2 fun _ w => extended_closed_under_scalar (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 w) a v) (submodule_span_contains_image c)
  have z0 : z ≠ 0 := fun q => d (by rw [← x1, mulVec_mulVec, k, q, zero_smul, zero_mulVec])
  refine ⟨ε, f, smul_right_injective _ z0 (show z • _ = z • e by rw [← mul_smul_comm, ← k, ← mul_assoc, f.id]), submodule_span_contains_image c,
    fun ω w => (f.exists_commute s.top (ω := map_ofReal_formula ω) (rational_centralizer_maps_to_R (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 w)) fun _ _ => trivial).imp fun _ => And.right⟩
theorem eigenvalue_equation_for_P_e (h : x ∈ D.X) (m : x ∈ real_span_lie 𝔱) (σ : ℂ ≃+* ℂ) : σ ∘ (-I • unit_conjugate x) ∈ cons_bit 𝔱 ∧ ∀ y, commutator_x D.L (σ ∘ (-I • unit_conjugate x))
    (commutator_x D.L (σ ∘ (-I • unit_conjugate x)) (commutator_x D.L (σ ∘ (-I • unit_conjugate x)) y)) = commutator_x D.L (σ ∘ (-I • unit_conjugate x)) y :=
  ⟨span_closed_under_sigma σ (Submodule.smul_mem _ _ (maps_into m)), property_from_galois_invariance σ fun y => by
    simp only [commutator_x, ← sigma_commutes_with_ad_product]
    rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', ad_smul_linear_bilinear_symplectic_bounds, smul_pow, ad_left_cubed_is_neg_self (bounded_lattice_approximation.mem_limit_set_implies_in_domain h), smul_neg, ← neg_smul,
      show -(-I) ^ 3 = -I by rw [neg_pow, I_pow_three]; ring]⟩

theorem predicate_transfer_under_hypotheses (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (field_special_element_in_closure : F.special_element_in_closure) (on : automorphic_forms_lie_algebra.local_trivialization_exists) (S : zeta_measure_structure) : ext_implies_eigenspace_condition S := fun X D U y ex => by
  have s := from_simple_lie_algebra_realization field_descent_valuation_3 ex.1
  have key := fun e ε V x 𝔱 h_projection_var (h : idempotent_projection_properties D.L (cons_bit (closure_transfer_across_spans D U)) e) (h₀ : idempotent_projection_properties D.L ⊤ ε) (exp_decay_factor : ε * e = e) (a : D.good_sequence_properties V y)
    (o : ∀ a ∈ V, ∀ b ∈ closure_transfer_across_spans D U, ad D.L ℚ a *ᵥ b ∈ closure_transfer_across_spans D U) (w : x ∈ D.shifted_set V y) (m : x ∈ real_span_lie h_projection_var) (l : h_projection_var ≤ 𝔱) (l' : h_projection_var ≤ V)
    (c1 : 𝔱 ≤ D.exists_commute 𝔱) (c2 : ⊤ ⊓ D.exists_commute 𝔱 ≤ 𝔱) (abs_le_one_cases : closure_transfer_across_spans D U ⊓ D.exists_commute h_projection_var ≤ h_projection_var) =>
    main_structure_theorem_simple_lie_algebra_realization X.lie.2.2.2.2.2.1 X.lie.2.2.1 s h h₀ exp_decay_factor (top_inf_le_t_implies_span_membership w.1 (real_span_mono.2 l m) c1 c2) (matrix_entry_bound_conjTranspose w.1 m (fun t u => o t (l' u))
      (l.trans (order_reversal (l.trans c1))) abs_le_one_cases) (orthogonal_antitone l) (eigenvalue_equation_for_P_e w.1 m) fun ι _ _ R r1 r2 minimum_exponential_sum_implies_zero_derivative => LinearMap.ext fun b =>
        have ho : bounded_integral_element_diophantine_approximation_valuation_3 D.L R (cons_bit V) := fun a u b _ => r2 a (bracket_span_closure o a u) b
        (h.surj_onto_image s b).elim fun c k => by
          rw [← r1, ← k.2, r1]
          exact map_zero_witt_vector_filtration_construction X le_H_plus_one_times_pi galois_gl_finite_fiber_3 field_descent_valuation_3 on ex (ex.2.1.trans (point_stabilizer_le_submodule a)) ho
            (structure_equiv_lift.move a w ho fun σ => (minimum_exponential_sum_implies_zero_derivative σ).imp fun _ u => ⟨u.1, fun b _ => u.2 b⟩) c k.1
  refine ⟨?_, fun e V x 𝔱 f a o w t c l => ?_⟩
  · have n := preserved_by_extension_simple_lie_algebra_realization_2 ex.1.1
    have a := mem_V_implies_mem_annihilator_pair n
    obtain ⟨x, w, cm⟩ := closure_nonempty_iff.1 ⟨y, (field_special_element_in_closure D).2.2 _ y a⟩
    obtain ⟨h_projection_var, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := intermediate_submodule_existence (point_stabilizer_le_submodule ⟨w.1, a.2.1, sub_add_cancel x y ▸ add_mem w.2 a.2.2⟩) fun z v =>
      mem_iff_ad_zero.2 fun b u => cm.2.le (Submodule.subset_span ⟨b, u, z, v, rfl⟩)
    obtain ⟨𝔱, bound_iterated, -, card_le_two_pow_T, block_matrix_assembly⟩ := intermediate_submodule_existence le_top a3
    have m := real_span_mono.2 a1 (projection_satisfies_relation w.1).2.2
    obtain ⟨k, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (closure_transfer_across_spans D U ⊓ h_projection_var))
    obtain ⟨c, -, hc⟩ := gen w.1 hg fun b u => mem_span_iff_ad_zero.1 (coe_mem_real_span (a3 u.2)) x m
    obtain ⟨c1, c2⟩ := hc _ rfl
    obtain ⟨T, -, t1, t2⟩ := s.c_vertex_element
    refine ⟨_, c1.1, fun b u => annihilator_pair_le_join n (mem_annihilator_iff_mul_vec.2 fun d v => lift_membership_iff.1 ?_)⟩
    rw [ad_product_commutes_with_embedding, ← t2 _ (set_Q_membership v), mulVec_sum]
    refine sum_mem fun e f => ?_
    replace f := (t1 e).1 f
    obtain ⟨ε, e1, e2, -⟩ := unit_sum_mod_p s f
    obtain ⟨_, ⟨p, rfl⟩, q, q_bracket_bound, pm_identity⟩ := Submodule.mem_sup.1 ((key e ε _ x 𝔱 h_projection_var f e1 e2 a (fun _ => mem_annihilator_iff_mul_vec.1) w m bound_iterated a2 card_le_two_pow_T block_matrix_assembly
      fun z v => a_le_t_minus_invR_times_J_with_Q ⟨mem_annihilator_iff_mul_vec.2 (n.2.1 z v.1), v.2⟩).1 (rational_to_complex_matrix_embedding D.n b) fun t v v' => bilinear_on_spans (S := ⊥) (fun z k => (ad_product_commutes_with_embedding z b).symm.trans (by
        rw [c2 z k (mem_iff_ad_zero.1 (a3 c1.2) z k.2) b u, map_zero])) t (complex_span_inf.ge ⟨v' ▸ f.le t, v⟩))
    rw [← pm_identity, ad_additive_adjoint_structure_constants, add_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie q, show ad D.L ℂ (e *ᵥ rational_to_complex_matrix_embedding D.n d) *ᵥ q = 0 from (Submodule.mem_iInf _).1
      ((Submodule.mem_iInf _).1 q_bracket_bound _) ⟨_, rfl⟩, neg_zero, add_zero]
    exact s.sub _ (f.le _) _ (f.le _)
  · obtain ⟨ε, e1, e2, g_inverse_lipschitz, eventually_property_c_at_top⟩ := unit_sum_mod_p s (eigenvalue_equiv_extended_module.1 f)
    obtain ⟨-, matrix_right_inverse, σ, ν, matrix_left_inverse⟩ := key e ε V x 𝔱 𝔱 (eigenvalue_equiv_extended_module.1 f) e1 e2 a o w t.2.2 le_rfl l c.ge (inf_le_right.trans c.le)
      (inf_le_right.trans c.le)
    exact ⟨matrix_right_inverse, ε, σ, _, ν, e1.id, e2, g_inverse_lipschitz, eventually_property_c_at_top, rfl, matrix_left_inverse⟩

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.R
