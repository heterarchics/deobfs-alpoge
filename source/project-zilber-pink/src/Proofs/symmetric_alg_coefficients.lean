import Proofs.monomial_eval_finsupp

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.C
open Matrix Complex matrix_quadratic_form_bounds Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}
open Finsupp (degree mapDomain linearCombination)

section
variable {κ : Type} {n N : ℕ} {α : Fin n → κ →₀ ℕ}
theorem coeff_linear_combination_symmetric_algebra_coefficients (x : κ → ℂ) (a : Fin n →₀ ℕ) : monomial_to_poly (monomial_two_var α x) a = monomial_to_poly x (linearCombination ℕ α a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b h h' => rw [map_add, S_multiplicative, S_multiplicative, h, h']
  | single i e => rw [Finsupp.linearCombination_single, monomial_eval_nsmul, monomial_eval_single]; rfl
theorem degree_linear_combination_eq_degree_mul_N (h : ∀ i, degree (α i) = N) (a : Fin n →₀ ℕ) : degree (linearCombination ℕ α a) = degree a * N := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b h h' => rw [map_add, map_add, map_add, h, h', add_mul]
  | single i e => rw [Finsupp.linearCombination_single, map_nsmul, h, Finsupp.degree_single, smul_eq_mul]
theorem rep (a : Fin n →₀ ℕ) : ∀ e, degree a = e → ∃ j : Fin e → Fin n, linearCombination ℕ α a = ∑ i, α (j i) := by
  induction a using Finsupp.induction_linear with
  | zero => rintro _ rfl; exact ⟨Fin.elim0, by simp⟩
  | add a b h h' =>
    rintro _ rfl
    obtain ⟨j, hj⟩ := h _ rfl
    obtain ⟨j', hj'⟩ := h' _ rfl
    rw [map_add, map_add]
    exact ⟨Fin.append j j', by simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, hj, hj']⟩
  | single i e =>
    rintro _ rfl
    exact ⟨fun _ => i, by simp⟩
end

theorem scaling (l : symplectic_orbit_axioms_bundle) (bound_iterated : germ_valuation_axioms) {T : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) {s : optional_ordered_pair r → ℂ} (s0 : ∀ o, s o ≠ 0) :
    ∃ T' ∈ extended_siegel_domain g r, ∃ t : ℂ, (fun k => s k.1 * co M T k) = t • co M T' := by
  choose w hw using fun o => (⟨_, ex_log_div_2pi_i_eq_self (s0 o)⟩ : ∃ w, ex w = s o)
  obtain ⟨S, witt_trunc_lift, e⟩ := symmetric_decomposition_of_function w
  refine ⟨_, (shift_by_symmetric_scales_coefficient l bound_iterated h witt_trunc_lift).1, ex (w none), funext fun k => ?_⟩
  rw [Pi.smul_apply, (shift_by_symmetric_scales_coefficient l bound_iterated h witt_trunc_lift).2, ← hw, e, exp_addition_formula, smul_eq_mul, mul_assoc]

theorem main_result_placeholder_symmetric_algebra_coefficients (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (bound_iterated : germ_valuation_axioms) (good : base_data_existence_prop) (graded_alg_hom_iterated : measurable_bounded_measurable_bounded_integrability) (cl : prop_canonical_bound) : symmetric_sub_algebra_nonempty := by
  refine fun g => chain_threshold_structure.mono (good g) fun M _ ⟨c₁, 𝒯, hg⟩ r 𝔲 witt_trunc_lift => ?_
  classical
  have b := graded_alg_hom_iterated g r M c₁ 𝒯 hg
  obtain ⟨𝔭, T₀, a₀, e₀, -⟩ := lie_subalgebra_existence_symmetric_algebra_coefficients G l (g := g) (r := r)
  have im := (cl g r M c₁ 𝒯 hg 𝔭 T₀ a₀).2.2.2
  rw [e₀] at im
  let φ : (optional_ordered_pair r → ℤ) →ₗ[ℤ] (exists_renaming_subgroup 𝔲 → ℚ) := Fintype.linearCombination ℤ fun o v => v.1 o
  have hφ : ∀ a, a ∈ (LinearMap.ker φ).toAddSubgroup ↔ ∀ v ∈ exists_renaming_subgroup 𝔲, ∑ o, (a o : ℚ) * v o = 0 := fun a => by
    simp only [φ, Submodule.mem_toAddSubgroup, LinearMap.mem_ker, Fintype.linearCombination_apply, funext_iff,
      Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul, Pi.zero_apply, Subtype.forall, Pi.mul_apply, Pi.intCast_apply]
  obtain ⟨t, ht⟩ := (Submodule.fg_iff_addSubgroup_fg _).1 (IsNoetherian.noetherian (LinearMap.ker φ))
  rw [← ht] at hφ
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ a ∈ t, ∀ o, (a o).natAbs ≤ K :=
    ⟨t.sup fun a => Finset.univ.sup fun o => (a o).natAbs, fun a h o =>
      (Finset.le_sup (f := fun o => (a o).natAbs) (Finset.mem_univ o)).trans
        (Finset.le_sup (f := fun a => Finset.univ.sup fun o => (a o).natAbs) h)⟩
  let A : Set (coefficient_sum_type g r M →₀ ℕ) := {β | ∀ v ∈ exists_renaming_subgroup 𝔲, wt v β = ∑ o, ((K + 1 : ℕ) : ℚ) * v o}
  have dA : ∀ β ∈ A, degree β = Fintype.card (optional_ordered_pair r) * (K + 1) := fun β h => by
    have := h 1 (.inl rfl)
    simp only [wt_one_eq_degree, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact_mod_cast this
  have triangular_action_conditions : 0 < Fintype.card (optional_ordered_pair r) * (K + 1) := Nat.mul_pos Fintype.card_pos K.succ_pos
  generalize Fintype.card (optional_ordered_pair r) * (K + 1) = N at dA triangular_action_conditions
  have := ((Finsupp.finite_of_degree_le N).subset fun β h => (dA β h).le).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  obtain ⟨α, hα, fintype_index⟩ : ∃ α : Fin n → coefficient_sum_type g r M →₀ ℕ, (∀ i, α i ∈ A) ∧ ∀ β ∈ A, ∃ i, α i = β :=
    ⟨fun i => e.symm i, fun i => (e.symm i).2, fun β h => ⟨e ⟨β, h⟩, by simp⟩⟩
  have dg := fun i => dA _ (hα i)
  have hom : ∀ i i', equivalent_quadratic_forms 𝔲 (α i) (α i') := fun i i' => equiv_iff_separating_set.2 fun v h => (hα i v h).trans (hα i' v h).symm
  have up : ∀ o : optional_ordered_pair r, Function.update (fun _ => K + 1) o K + Pi.single o 1 = fun _ => K + 1 := fun o =>
    funext fun o' => by by_cases h : o' = o <;> simp [h]
  choose i₀ h₀ using fun c => fintype_index (p_is_unit c fun _ => K + 1) fun v _ => by rw [wt_apply, finsupp_pi_inverse]
  choose ι hι using fun c (k : coefficient_sum_type g r M) => fintype_index (p_is_unit c (Function.update (fun _ => K + 1) k.1 K) + Finsupp.single k 1)
    fun v _ => by rw [wt_apply, map_add, finsupp_pi_inverse, finsupp_to_pi_single, up]
  choose fin_sum_inclusion hp using fun c i => fintype_index (p_is_unit c (extract_witness_from_existential_bounded_field_degree_framework (α i))) fun v h => by rw [← hα i v h, wt_apply, finsupp_pi_inverse, wt_apply]
  have jacobi_identity_triple : ∀ c β, β + degree β • α (i₀ c) = p_is_unit c (extract_witness_from_existential_bounded_field_degree_framework β) + linearCombination ℕ α (mapDomain (ι c) β) := fun c β => by
    induction β using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' =>
      rw [Finsupp.mapDomain_add, map_add, map_add, map_add, map_add, add_nsmul, add_add_add_comm, h, h',
        add_add_add_comm]
    | single k m =>
      rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single, hι, h₀, Finsupp.degree_single, finsupp_to_pi_single, pi_to_finsupp_single]
      conv_lhs => rw [← up k.1]
      simp only [map_add, pi_to_finsupp_single, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]
      abel
  have lam : ∀ c, ∀ a ∈ AddSubgroup.closure (t : Set (optional_ordered_pair r → ℤ)), ∃ (m : ℕ) (d : optional_ordered_pair r → ℕ) (z : Fin n →₀ ℕ),
      (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ p_is_unit c d = linearCombination ℕ α z := fun c a h => by
    have one : ∀ a ∈ AddSubgroup.closure (t : Set (optional_ordered_pair r → ℤ)), (∀ o, (a o).natAbs ≤ K) → ∃ (m : ℕ) (d : optional_ordered_pair r → ℕ)
        (z : Fin n →₀ ℕ), (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ p_is_unit c d = linearCombination ℕ α z := fun a h h' => by
      have e : ∀ o, ((K + 1 + a o).toNat : ℤ) = K + 1 + a o := fun o => by have := h' o; omega
      obtain ⟨i, hi⟩ := fintype_index (p_is_unit c fun o => (K + 1 + a o).toNat) fun v boolean_component_weight => by
        rw [wt_apply, finsupp_pi_inverse, ← add_zero (∑ o, ((K + 1 : ℕ) : ℚ) * v o), ← (hφ a).1 h v boolean_component_weight, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun o _ => by rw [← Int.cast_natCast, e]; push_cast; ring
      exact ⟨1, fun o => (K + 1 + a o).toNat, Finsupp.single i 1, fun o => by rw [e]; simp, by simp [hi]⟩
    refine AddSubgroup.closure_induction'' (fun a h => ?_) (fun a h => ?_) ?_ (fun a a' _ _ h h' => ?_) h
    · exact one a (AddSubgroup.subset_closure h) (hK a h)
    · exact one _ (neg_mem (AddSubgroup.subset_closure h)) fun o => by simpa using hK a h o
    · exact ⟨0, 0, 0, by simp, by simp⟩
    · obtain ⟨m, d, z, h1, h2⟩ := h
      obtain ⟨m', d', z', h_coeff_eq_15, h2'⟩ := h'
      exact ⟨m + m', d + d', z + z', fun o => by
        rw [Pi.add_apply, Pi.add_apply, Nat.cast_add, h1, h_coeff_eq_15]; push_cast; ring, by rw [map_add, map_add, h2, h2']⟩
  have p_mul_v_basis_j_nonzero : ∀ {x : coefficient_sum_type g r M → ℂ} {c}, (∀ o, x (o, c o) ≠ 0) → ∀ d, monomial_to_poly x (p_is_unit c d) ≠ 0 := fun h d => by
    rw [multiset_prod_eval_eq_prod_pow]; exact Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (h o)
  have gen : ∀ T ∈ extended_siegel_domain g r, ∀ s : Finset (coefficient_sum_type g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, equivalent_quadratic_forms 𝔲 β β') →
      ∃ (γ : coefficient_sum_type g r M →₀ ℕ) (e : ℕ), (∀ k ∈ γ.support, co M T k ≠ 0) ∧
        ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ l, α (j l) := fun T hT s hs => by
    choose c hc using (b.off T hT).2
    rcases s.eq_empty_or_nonempty with rfl | ⟨β₀, hβ₀⟩
    · exact ⟨0, 0, by simp, by simp⟩
    obtain ⟨n₀, d₀, hd⟩ : ∃ (n₀ : ℕ) (d₀ : optional_ordered_pair r → ℕ), ∀ o, extract_witness_from_existential_bounded_field_degree_framework β₀ o + d₀ o = n₀ * (K + 1) :=
      ⟨Finset.univ.sup (extract_witness_from_existential_bounded_field_degree_framework β₀), fun o => _ - extract_witness_from_existential_bounded_field_degree_framework β₀ o, fun o => Nat.add_sub_cancel'
        ((Finset.le_sup (Finset.mem_univ o)).trans (Nat.le_mul_of_pos_right _ K.succ_pos))⟩
    have : ∀ β ∈ s, ∀ᶠ m : ℕ in atTop, ∃ z, β + (p_is_unit c d₀ + m • α (i₀ c)) = linearCombination ℕ α z := fun β hβ => by
      obtain ⟨m, d, z, h1, h2⟩ := lam c (fun o => (extract_witness_from_existential_bounded_field_degree_framework β o : ℤ) - extract_witness_from_existential_bounded_field_degree_framework β₀ o) ((hφ _).2 fun v boolean_component_weight => by
        have := equiv_iff_separating_set.1 (hs β hβ β₀ hβ₀) v boolean_component_weight
        rw [wt_apply, wt_apply, ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
        simpa only [Int.cast_sub, Int.cast_natCast, sub_mul] using this)
      refine (eventually_ge_atTop (degree β + m)).mono fun m' h => ?_
      obtain ⟨m'', rfl⟩ := Nat.exists_eq_add_of_le h
      refine ⟨mapDomain (ι c) β + z + Finsupp.single (i₀ c) (n₀ + m''), ?_⟩
      have : p_is_unit c (extract_witness_from_existential_bounded_field_degree_framework β) + p_is_unit c d₀ + m • α (i₀ c) = p_is_unit c d + n₀ • α (i₀ c) := by
        rw [h₀, ← map_nsmul, ← map_nsmul, ← map_add, ← map_add, ← map_add]
        refine congrArg _ (funext fun o => ?_)
        have := hd o
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        zify at this ⊢
        linear_combination this - h1 o
      rw [map_add, map_add, Finsupp.linearCombination_single, ← h2, add_nsmul, add_nsmul, add_nsmul]
      calc _ = β + degree β • α (i₀ c) + p_is_unit c d₀ + m • α (i₀ c) + m'' • α (i₀ c) := by abel
        _ = p_is_unit c (extract_witness_from_existential_bounded_field_degree_framework β) + p_is_unit c d₀ + m • α (i₀ c) + linearCombination ℕ α (mapDomain (ι c) β) + m'' • α (i₀ c) := by
          rw [jacobi_identity_triple]; abel
        _ = _ := by rw [this]; abel
    obtain ⟨m, hm⟩ := ((eventually_all_finset s).2 this).exists
    obtain ⟨z₀, e₀⟩ := hm β₀ hβ₀
    refine ⟨p_is_unit c d₀ + m • α (i₀ c), degree z₀, monomial_eval_ne_zero_iff.1 (by
      rw [S_multiplicative, monomial_eval_nsmul, h₀]; exact mul_ne_zero (p_mul_v_basis_j_nonzero hc _) (pow_ne_zero _ (p_mul_v_basis_j_nonzero hc _))), fun β hβ => ?_⟩
    obtain ⟨z, e⟩ := hm β hβ
    rw [e]
    refine rep z _ (Nat.eq_of_mul_eq_mul_right triangular_action_conditions ?_)
    rw [← degree_linear_combination_eq_degree_mul_N dg, ← degree_linear_combination_eq_degree_mul_N dg, ← e, ← e₀, map_add, map_add _ β₀, (hs β hβ β₀ hβ₀).1]
  refine ⟨⟨n, α, Finset.univ.filter fun V => ∃ U ∈ 𝒯, ∃ c : optional_ordered_pair r → separating_model_data g M, ∀ i, (∀ x : coefficient_sum_type g r M → ℂ,
    (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → monomial_to_poly x (α i) ≠ 0) → i ∈ V, witt_trunc_lift,
    ⟨fun T hT e => ?_, fun T hT => ?_, fun y _ ⟨V, hV, construction_exists⟩ hy => ?_⟩, fun T hT T' hT' => ⟨fun ⟨ρ, product_triple_homomorphism, hρ⟩ => ?_, ?_⟩,
    fun π i => fintype_index _ fun v h => ?_, hom, gen⟩⟩
  · choose c hc using (b.off T hT).2
    exact p_mul_v_basis_j_nonzero hc (fun _ => K + 1) (by rw [← h₀]; exact congrFun e (i₀ c))
  · obtain ⟨⟨U, hU, h⟩, h'⟩ := b.off T hT
    choose c hc using h'
    exact ⟨Finset.univ.filter fun i => monomial_to_poly (co M T) (α i) ≠ 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, U, hU, c,
      fun i a => Finset.mem_filter.2 ⟨Finset.mem_univ _, a _ (Finset.prod_ne_zero_iff.1 h) hc⟩⟩,
      Finset.prod_ne_zero_iff.2 fun i h => (Finset.mem_filter.1 h).2⟩
  · obtain ⟨U, hU, c, hc⟩ := (Finset.mem_filter.1 hV).2
    replace hc := fun i h => Finset.prod_ne_zero_iff.1 construction_exists i (hc i h)
    have sign_type_int_pair : ∀ z z', linearCombination ℕ α z = linearCombination ℕ α z' → monomial_to_poly y z = monomial_to_poly y z' := fun z z' e => by
      have := hy (degree z) (monomial z 1 - monomial z' 1) ((isHomogeneous_monomial _ rfl).sub (isHomogeneous_monomial _
        (Nat.eq_of_mul_eq_mul_right triangular_action_conditions (by rw [← degree_linear_combination_eq_degree_mul_N dg, ← degree_linear_combination_eq_degree_mul_N dg, e])))) fun T _ => by
          rw [map_sub, eval_monomial_symmetric_algebra_coefficients, eval_monomial_symmetric_algebra_coefficients, coeff_linear_combination_symmetric_algebra_coefficients, coeff_linear_combination_symmetric_algebra_coefficients, e, sub_self]
      rwa [map_sub, eval_monomial_symmetric_algebra_coefficients, eval_monomial_symmetric_algebra_coefficients, one_mul, one_mul, sub_eq_zero] at this
    obtain ⟨w, hw, embed_torsion⟩ := rational_independence_exponentiation (Set.range fun o i => (extract_witness_from_existential_bounded_field_degree_framework (α i) o : ℚ)) (fun i => y (fin_sum_inclusion c i))
      (fun i => hc _ fun x _ h => hp c i ▸ p_mul_v_basis_j_nonzero h _) fun p q h => by
        have := sign_type_int_pair (∑ i, Finsupp.single (fin_sum_inclusion c i) (p i)) (∑ i, Finsupp.single (fin_sum_inclusion c i) (q i)) (by
          simp only [map_sum, Finsupp.linearCombination_single, hp, ← map_nsmul (p_is_unit c)]
          rw [← map_sum, ← map_sum]
          refine congrArg _ (funext fun o => ?_)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact_mod_cast h (fun i => (extract_witness_from_existential_bounded_field_degree_framework (α i) o : ℚ)) ⟨o, rfl⟩)
        simpa only [monomial_eval_finset_sum, monomial_eval_single] using this
    rw [← Set.range_comp, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨τ, rfl⟩ := hw
    have y0_in_domain_X : y (i₀ c) ≠ 0 := hc _ fun x _ h => h₀ c ▸ p_mul_v_basis_j_nonzero h _
    have one_le_y_x : ∀ k, (∀ x : coefficient_sum_type g r M → ℂ, (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → x k ≠ 0) →
        ex (τ k.1) * y (ι c k) ≠ 0 := fun k h => mul_ne_zero (complex_exp_ne_zero_torus_fourier_theta_series _) (hc _ fun x a a' => by
      rw [hι, S_multiplicative, monomial_eval_single, pow_one]; exact mul_ne_zero (p_mul_v_basis_j_nonzero a' _) (h x a a'))
    obtain ⟨T, hT, par⟩ := im (fun k => ex (τ k.1) * y (ι c k)) ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun u h =>
      one_le_y_x _ fun x a _ => a u h⟩, fun o => ⟨c o, one_le_y_x _ fun x _ a => a o⟩⟩ fun m P hP h => by
        have := hy _ (X (i₀ c) * bind₁ (fun k => C (ex (τ k.1)) * X (ι c k)) P) ((isHomogeneous_X _ _).mul
          (hP.aeval _ fun k => isHomogeneous_C_mul_X _ _)) fun T hT => by
            rw [map_mul, eval_X, eval_bind_eval]
            refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun n0 => ?_)
            have : ∀ o, co M T (o, c o) ≠ 0 := fun o z => n0 (by
              change monomial_to_poly _ _ = 0
              rw [h₀, multiset_prod_eval_eq_prod_pow]
              exact Finset.prod_eq_zero (Finset.mem_univ o) (by rw [z, zero_pow K.succ_ne_zero]))
            obtain ⟨T', hT', s, e⟩ := scaling (M := M) l bound_iterated hT fun o => mul_ne_zero (complex_exp_ne_zero_torus_fourier_theta_series (τ o))
              (p_mul_v_basis_j_nonzero this (Function.update (fun _ => K + 1) o K))
            rw [← mul_eq_zero_of_right (s ^ m) (h T' hT'), ← hom_preserves_smul hP, ← e]
            congr 2
            funext k
            rw [map_mul, eval_C, eval_X, mul_assoc]
            exact congrArg _ (by change monomial_to_poly _ _ = _; rw [hι, S_multiplicative, monomial_eval_single, pow_one])
        rw [map_mul, eval_X, eval_bind_eval] at this
        simpa only [map_mul, eval_C, eval_X] using (mul_eq_zero.1 this).resolve_left y0_in_domain_X
    refine ⟨T, hT, relation_trans_bounded_dependence_structure (weighted_degree_preservation dg par) (frac_ring_poly_relation_is_symmetric ⟨y (i₀ c) ^ N, pow_ne_zero _ y0_in_domain_X, funext fun i => ?_⟩)⟩
    have := sign_type_int_pair (Finsupp.single i 1 + Finsupp.single (i₀ c) N) (Finsupp.single (fin_sum_inclusion c i) 1 + mapDomain (ι c) (α i)) (by
      simp only [map_add, Finsupp.linearCombination_single, one_smul, hp, ← jacobi_identity_triple, dg])
    simp only [S_multiplicative, monomial_eval_single, pow_one, monomial_eval_map_domain] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, this, embed_torsion]
    refine (monomial_eval_mul_symmetric_algebra_coefficients _ _ _).trans ?_
    rw [exp_wt_commutes, wt_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp, Rat.cast_natCast, mul_comm (τ _)]
  · have cr : ∀ β β', equivalent_quadratic_forms 𝔲 β β' → monomial_to_poly (co M T') β * monomial_to_poly (co M T) β' = monomial_to_poly (co M T') β' * monomial_to_poly (co M T) β := fun β β' h => by
      obtain ⟨γ, e, j, j', n0, k⟩ := pair_representation_set (gen T' hT') h
      have s : ∀ j : Fin e → Fin n, ∏ i, monomial_two_var α (co M T') (j i) = ρ ^ e * ∏ i, monomial_two_var α (co M T) (j i) := fun j => by
        simp [hρ, Finset.prod_mul_distrib]
      refine mul_right_cancel₀ n0 ?_
      rw [mul_right_comm, (k _).1, mul_right_comm _ (monomial_to_poly (co M T) β), (k _).2, s, s, ← (k _).1, ← (k _).2]
      ring
    choose c hc using (b.off T hT).2
    have e1 : ∀ k, co M T' k = co M T' (k.1, c k.1) / co M T (k.1, c k.1) * co M T k := fun k => by
      rw [div_mul_eq_mul_div, eq_div_iff (hc _)]
      simpa using cr (Finsupp.single k 1) (Finsupp.single (k.1, c k.1) 1) (same_support_implies_equiv (by simp))
    obtain ⟨w, hw, embed_torsion⟩ := rational_independence_exponentiation (exists_renaming_subgroup 𝔲) (fun o => co M T' (o, c o) / co M T (o, c o))
      (fun o => let ⟨u, h⟩ := (b.off T' hT').2 o; left_ne_zero_of_mul ((e1 (o, u)).symm.trans_ne h)) fun p q h => by
        simp only [div_pow, Finset.prod_div_distrib, ← multiset_prod_eval_eq_prod_pow]
        rw [div_eq_div_iff (p_mul_v_basis_j_nonzero hc _) (p_mul_v_basis_j_nonzero hc _)]
        exact cr _ _ (equiv_iff_separating_set.2 fun v boolean_component_weight => by rw [wt_apply, wt_apply, finsupp_pi_inverse, finsupp_pi_inverse, h v boolean_component_weight])
    obtain ⟨a, S, m, e2⟩ := span_decomposition_characterization hw
    obtain ⟨m', g_inverse_lipschitz⟩ := shift_by_symmetric_scales_coefficient l bound_iterated hT (symm_from_span_membership witt_trunc_lift m)
    obtain ⟨γ, hγ, e⟩ := b.sep _ m' T' hT' ⟨ex a, complex_exp_ne_zero_torus_fourier_theta_series a, funext fun k => by
      rw [e1, Pi.smul_apply, g_inverse_lipschitz, embed_torsion, e2, exp_addition_formula, smul_eq_mul, mul_assoc]⟩
    exact ⟨γ, hγ, _, (orbit_under_symmetric_subspace l witt_trunc_lift hT).ge ⟨S, m, rfl⟩, e⟩
  · rintro ⟨γ, hγ, T₁, h, rfl⟩
    refine relation_trans_bounded_dependence_structure ?_ (weighted_degree_preservation dg (((b.mem γ).1 hγ).2 T₁ h.1))
    obtain ⟨S, m, rfl⟩ := (orbit_under_symmetric_subspace l witt_trunc_lift hT).le h
    choose c hc using (b.off T hT).2
    exact ⟨_, complex_exp_ne_zero_torus_fourier_theta_series (linear_map_from_multiset (α (i₀ c)) S), funext fun i =>
      (weight_function_shift_multiplicative l bound_iterated hT (symm_from_span_membership witt_trunc_lift m) (α i)).trans (by rw [linear_map_invariant_under_equivalence (hom i (i₀ c)) m]; rfl)⟩
  · rw [← hα i v h]
    induction α i using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' => rw [Finsupp.mapDomain_add, map_add, map_add, h, h']
    | single k e => simp

end theta_series_lie_algebra.C
