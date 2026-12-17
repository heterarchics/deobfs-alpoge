import Proofs.lattice_uniform_boundedness
import Proofs.height_integer_relations

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix Module Height

variable {g M H k : ℕ} {Λ Λ' h_22 : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin g) (Fin g) ℂ}

open Polynomial in
theorem roots_bounded_by_polynomial_list (R : List (List ℤ)) : ∃ Z : Finset ℂ, Z.card ≤ (R.map List.length).sum ∧
    ∀ x : ℂ, ∀ l ∈ R, (∃ a ∈ l, a ≠ 0) → l.foldr (fun (a : ℤ) s => a + x * s) 0 = 0 → x ∈ Z := by
  classical
  have one (l : List ℤ) : ∃ P : ℂ[X], P.natDegree ≤ l.length ∧ (P = 0 → ∀ a ∈ l, a = 0) ∧
      ∀ x, P.eval x = l.foldr (fun (a : ℤ) s => a + x * s) 0 := by
    induction l with
    | nil => exact ⟨0, le_rfl, by simp, by simp⟩
    | cons a l ih =>
      obtain ⟨P, d, z, e⟩ := ih
      refine ⟨C (a : ℂ) + X * P, ?_, fun o => ?_, fun x => by simp [e]⟩
      · rw [natDegree_C_add, List.length_cons, add_comm]
        exact natDegree_mul_le.trans (add_le_add natDegree_X_le d)
      · obtain rfl : a = 0 := by simpa using congrArg (eval 0) o
        exact List.forall_mem_cons.2 ⟨rfl, z (by simpa using o)⟩
  induction R with
  | nil => exact ⟨∅, le_rfl, by simp⟩
  | cons l R ih =>
    obtain ⟨Z, c, m⟩ := ih
    obtain ⟨P, d, z, e⟩ := one l
    refine ⟨P.roots.toFinset ∪ Z, (Finset.card_union_le _ _).trans (add_le_add
      ((Multiset.toFinset_card_le _).trans ((card_roots' P).trans d)) c), fun x => List.forall_mem_cons.2
        ⟨fun ⟨a, h, o⟩ r => ?_, fun l h o r => Finset.mem_union_right _ (m x l h o r)⟩⟩
    exact Finset.mem_union_left _ (Multiset.mem_toFinset.2 ((mem_roots fun q => o (z q a h)).2 ((e x).trans r)))

theorem finite_set_approximating_algebraic_numbers (M₀ : M ≠ 0) (z_sub_x_ne_zero : 8 ∣ M) (level : bounding_constant_definition g ∣ M) (H : ℕ) :
    ∃ S : Finset (Matrix (Fin g) (Fin g) ℂ), S.card ≤ ((bounded_integer_lists_iterated ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map
      List.length).sum ^ (M ^ g * M ^ g * (M ^ g * M ^ g)) ∧ ∀ (L : Type) [Field L] [NumberField L]
      (z : theta_data_structure g M L), finrank ℚ L ≤ H → mulHeight z.y ≤ H → ∃ Ω ∈ S, isomorphic_lattices (lattice_from_period_matrix_abelian_variety_classification z.Ω) (lattice_from_period_matrix_abelian_variety_classification Ω) := by
  classical
  obtain ⟨Z, c, m⟩ := roots_bounded_by_polynomial_list (bounded_integer_lists_iterated ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1))
  let code (Ω : {Ω : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_imaginary Ω}) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) :=
    evaluate_quadratic_form M Ω.1 b.1 / evaluate_quadratic_form M Ω.1 b.2
  refine ⟨(Fintype.piFinset fun _ => Z).image fun x => if h : ∃ Ω, code Ω = x then h.choose.1 else 0,
    Finset.card_image_le.trans ?_, fun L _ _ z hd hy => ?_⟩
  · simpa using Nat.pow_le_pow_left c _
  have h : ∃ Ω, code Ω = code ⟨_, z.symm_implies⟩ := ⟨_, rfl⟩
  refine ⟨h.choose.1, Finset.mem_image.2 ⟨_, Fintype.mem_piFinset.2 fun b => ?_, dif_pos h⟩, ?_⟩
  · obtain ⟨κ, infinite_place_coefficient_data, e⟩ := z.polarization_condition_dual_rational_subgroup
    obtain ⟨l, a, o, r⟩ := integer_relation_from_height_bound z.i hd ((quotient_mul_height_bound z.y b.1 b.2).trans hy)
    refine m _ l a o ?_
    simpa only [code, e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ infinite_place_coefficient_data, Function.comp_apply] using r
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (nonvanishing_of_nonzero_coefficients z.symm_implies (even_iff_two_dvd.2 (.trans (by decide) z_sub_x_ne_zero)) M₀ 0)
  replace hb : evaluate_quadratic_form M z.Ω b ≠ 0 := fun q => hb (by
    rw [theta_shift_identity_matrix_quadratic_forms_2 z.symm_implies, sqrt_eight_lambda_eta, zero_add, show relation_data_fast_growing_bounds_algebraic _ _ = 0 from q, mul_zero, Pi.zero_apply])
  refine uniform_boundedness_result z M₀ level h.choose.2 (κ := evaluate_quadratic_form M z.Ω b / evaluate_quadratic_form M h.choose.1 b) (funext fun a => ?_)
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show _ / _ = _ / _ from congrFun h.choose_spec (a, b),
    div_mul_cancel₀ _ hb]

theorem finite_subgroups_containing_lattice (k₀ : k ≠ 0) (Ω : Matrix (Fin g) (Fin g) ℂ) : ∃ S : Finset (AddSubgroup (Fin g → ℂ)),
    S.card ≤ 2 ^ k ^ (g + g) ∧ ∀ Λ ≤ lattice_from_period_matrix_abelian_variety_classification Ω, (∀ z ∈ lattice_from_period_matrix_abelian_variety_classification Ω, k • z ∈ Λ) → Λ ∈ S := by
  classical
  have := NeZero.mk k₀
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin g ⊕ Fin g → ℤ) →+ Fin g → ℂ, lattice_from_period_matrix_abelian_variety_classification Ω = φ.range := ⟨_, rfl⟩
  rw [hφ]
  let r (m : Fin g ⊕ Fin g → ℤ) (j) : ZMod k := m j
  refine ⟨Finset.univ.image fun T : Set _ => .closure (φ '' (r ⁻¹' T)), Finset.card_image_le.trans (by simp),
    fun Λ le h => Finset.mem_image.2 ⟨r '' (φ ⁻¹' Λ), Finset.mem_univ _, le_antisymm ?_ fun v ratio_le_sum_cross => ?_⟩⟩
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨m, ⟨m', a, e⟩, rfl⟩
    choose q hq using fun j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun e j)
    rw [show m = m' + k • q from funext fun j => by simp [← hq], map_add, map_nsmul]
    exact add_mem a (h _ ⟨q, rfl⟩)
  · obtain ⟨m, rfl⟩ := le ratio_le_sum_cross
    exact AddSubgroup.subset_closure ⟨m, ⟨m, ratio_le_sum_cross, rfl⟩, rfl⟩

theorem computable_growth_bound_matrix_quadratic_forms {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (p : computable_degree_bound_with_matrix_exists_matrix_quadratic_forms_2) (hM : Computable M) (hC : Computable₂ C)
    (h : height_bound_family M C) (level : ∀ g, bounding_constant_definition g ∣ M g) : wit_pigeonhole_existence := by
  classical
  obtain ⟨H, hH, k⟩ := main_existence_with_computable_bound p hM hC h
  obtain ⟨W, hW, e⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((bounded_integer_lists_iterated ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, galois_stabilizer_arithmetic.prime_ideal_containment_set.computable_nat_list_sum (galois_stabilizer_arithmetic.prime_ideal_containment_set.map computability_bounded_lists_params (galois_stabilizer_arithmetic.prime_ideal_containment_set.computable_list_length_computable_function_closure_5 .snd)), fun _ => rfl⟩
  have hB : Computable fun x : ℕ × ℕ => W (3 ^ H x.1) ^ (M x.2 ^ x.2 * M x.2 ^ x.2 * (M x.2 ^ x.2 * M x.2 ^ x.2)) *
      2 ^ x.1.factorial ^ (x.2 + x.2) := by fun_prop
  refine ⟨_, galois_stabilizer_arithmetic.prime_ideal_containment_set.computable_nat_list_sum (galois_stabilizer_arithmetic.prime_ideal_containment_set.map (h := fun n g => W (3 ^ H n) ^ (M g ^ g * M g ^ g * (M g ^ g * M g ^ g)) *
    2 ^ n.factorial ^ (g + g)) (galois_stabilizer_arithmetic.prime_ideal_containment_set.computable_list_range_computable_function_closure_5 .succ) hB), fun n g hg => ?_⟩
  obtain ⟨S, c, m⟩ := finite_set_approximating_algebraic_numbers (h g).1 (h g).2.1 (level g) (3 ^ H n)
  choose T c' m' using finite_subgroups_containing_lattice (g := g) n.factorial_ne_zero
  refine ⟨S.biUnion T, (Finset.card_biUnion_le_card_mul _ _ _ fun Ω _ => c' Ω).trans
    ((Nat.mul_le_mul_right _ (e _ ▸ c)).trans (le_sum_range_map_matrix_quadratic_forms_2 (fun g => W (3 ^ H n) ^ (M g ^ g * M g ^ g *
      (M g ^ g * M g ^ g)) * 2 ^ n.factorial ^ (g + g)) hg)), ?_⟩
  rintro _ ⟨K, _, A, σ, U, t, u, Ω, N, rfl, hK, good, x, s, d, a, b, rfl⟩
  obtain ⟨L, _, z, rfl, deg, ht⟩ := k n K A σ U t u Ω N hK hg good x s d
    (fun v q => (a v q).imp fun _ => Eq.symm) fun v => b _ ⟨v, rfl⟩
  obtain ⟨Ω, mem, φ, hφ⟩ := m L z (deg.trans (Nat.lt_pow_self (by decide)).le) (mul_height_from_log_height ht)
  let ψ := φ.symm.trans (N.toLinearEquiv' (N.invertibleOfIsUnitDet d.isUnit))
  refine ⟨u.ker.comap ψ.toLinearMap.toAddMonoidHom, Finset.mem_biUnion.2 ⟨Ω, mem, m' _ _ (fun v q => ?_)
    fun v q => ?_⟩, ψ.symm, fun v => iff_of_eq (congrArg (· ∈ u.ker) (ψ.apply_symm_apply v))⟩
  · exact φ.apply_symm_apply v ▸ (hφ _).2 (a _ q)
  · rw [AddSubgroup.mem_comap, map_nsmul, AddMonoidHom.mem_ker, map_nsmul]
    exact b _ ((hφ _).1 ((φ.apply_symm_apply v).symm ▸ q))

end matrix_quadratic_forms_2
