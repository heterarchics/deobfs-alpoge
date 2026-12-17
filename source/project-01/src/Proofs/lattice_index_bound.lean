import Proofs.spectral_lattice_embedding

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : V (Fin g) →ₗ[ℝ] V (Fin g)} {T : V (Fin c) →ₗ[ℝ] V (Fin g)} {Λ : AddSubgroup (V (Fin g))}

private theorem linear_independent_exponential {ι : Type} (y : ι → V (Fin g))
    (hy : ∀ i j, y i - y j ∈ negation_closed_subgroup Λ → i = j) :
    LinearIndependent ℂ fun i (l : Λ) => ex (2 * sym (y i) l.1) := by
  let χ : ι → Multiplicative Λ →* ℂ := fun i =>
    { toFun := fun l => ex (2 * sym (y i) l.toAdd.1)
      map_one' := by simp [sym, ex]
      map_mul' := fun l l' => by simp [approximation_hypotheses_valuation_definitions.sym_add_right_theta_exponential_symmetry, mul_add, approximation_hypotheses_valuation_definitions.ex_additive_law] }
  suffices inj : Function.Injective χ from (linearIndependent_monoidHom (Multiplicative Λ) ℂ).comp χ inj
  refine fun i j e => hy i j fun l hl => ex_eq_one_implies_integer_complex_exponential_fundamentals (r := sym (y i - y j) l) ?_
  have e' : ex (2 * sym (y i) l) = ex (2 * sym (y j) l) := by
    simpa only [χ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] using DFunLike.congr_fun e (.ofAdd ⟨l, hl⟩)
  have sum : ((2 * sym (y i - y j) l : ℝ) : ℂ) + 2 * sym (y j) l = 2 * sym (y i) l := by
    rw [sub_eq_add_neg, approximation_hypotheses_valuation_definitions.sym_add_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_neg_left]
    push_cast
    ring
  exact mul_right_cancel₀ (approximation_hypotheses_valuation_definitions.exp_complex_nonzero _) ((approximation_hypotheses_valuation_definitions.ex_additive_law _ _).symm.trans ((congrArg ex sum).trans (e'.trans (one_mul _).symm)))

private noncomputable def choose_rep (g δ : ℕ) : (Fin g → ℤ) × (Fin g → ℤ) →+ V (Fin g) :=
  .mk' (fun l => (δ : ℝ)⁻¹ • lattice_span l) fun l l' => by rw [approximation_hypotheses_valuation_definitions.isogeny_addition_formula, smul_add]

private theorem nsmul_range_index_eq_delta_pow (g δ : ℕ) :
    (nsmulAddMonoidHom (α := (Fin g → ℤ) × (Fin g → ℤ)) δ).range.index = δ ^ (2 * g) := by
  simp [AddSubgroup.index_range_nsmul, two_mul]

private theorem lattice_containment_chain (le : Λ ≤ range_of_embedding g) : range_of_embedding g ≤ negation_closed_subgroup Λ := by
  rintro _ ⟨l, rfl⟩ y hy
  obtain ⟨l', rfl⟩ := le hy
  exact ⟨_, approximation_hypotheses_valuation_definitions.sym_of_embed_pair_formula l l'⟩

private theorem relative_index_comap_product (δ₀ : δ ≠ 0) (le : Λ ≤ range_of_embedding g) (exponent : ∀ l, δ • lattice_span l ∈ Λ) :
    (range_of_embedding g).relIndex (negation_closed_subgroup Λ) * ((negation_closed_subgroup Λ).comap (choose_rep g δ)).index = δ ^ (2 * g) := by
  have δ₁ : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 δ₀
  have h₁ : negation_closed_subgroup Λ ≤ (choose_rep g δ).range := fun y hy => by
    obtain ⟨l, hl⟩ := symplectic_integral_implies_lattice_element (x := (δ : ℝ) • y) fun l => (hy _ (exponent l)).elim fun n e => ⟨-n, by
      rw [approximation_hypotheses_valuation_definitions.sym_smul_right_theta_exponential_symmetry, ← approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_antisymmetric_theta_exponential_symmetry, Nat.cast_smul_eq_nsmul, e, Int.cast_neg]⟩
    exact ⟨l, ((eq_inv_smul_iff₀ δ₁).2 hl).symm⟩
  have h₂ : (range_of_embedding g).comap (choose_rep g δ) = (nsmulAddMonoidHom δ).range := by
    refine AddSubgroup.ext fun m => exists_congr fun l => ((eq_inv_smul_iff₀ δ₁).trans ?_)
    simp only [AddMonoidHom.mk'_apply, nsmulAddMonoidHom_apply, lattice_span, Prod.ext_iff, funext_iff, Prod.smul_fst,
      Prod.smul_snd, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
    norm_cast
  rw [← nsmul_range_index_eq_delta_pow, ← h₂, ← AddSubgroup.relIndex_mul_index (AddSubgroup.comap_mono (lattice_containment_chain le)),
    AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self h₁]

theorem bounded_linear_independent_functions (h : symmetric_positive_definite_imaginary Ω) (hN : Even N) (N₀ : N ≠ 0) (q₀ : q ≠ 0) (δ₀ : δ ≠ 0) (le : Λ ≤ range_of_embedding g)
    (exponent : ∀ l, δ • lattice_span l ∈ Λ) {α : Type} [Fintype α] {F : α → V (Fin g) → ℂ} (c_prime_is_valid : ∀ i, structure_differentiable_at_zero Ω q (F i))
    (period : ∀ i, ∀ l ∈ Λ, sqrt_eight_lambda_eta q ((N : ℝ) • l) (F i) = F i) (hi : LinearIndependent ℂ F) :
    Fintype.card α ≤ (q * N ^ 2) ^ g * (range_of_embedding g).relIndex (negation_closed_subgroup Λ) := by
  classical
  have q₁ : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q₀
  have N₁ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have δ₁ : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 δ₀
  have index := relative_index_comap_product δ₀ le exponent
  set D := (negation_closed_subgroup Λ).comap (choose_rep g δ)
  have D₀ : D.index ≠ 0 := right_ne_zero_of_mul (index ▸ pow_ne_zero _ δ₀)
  let := AddSubgroup.fintypeOfIndexNeZero D₀
  let y : _ ⧸ D → V (Fin g) := fun x => choose_rep g δ x.out
  let G : (_ ⧸ D) × α → V (Fin g) → ℂ := fun p => sqrt_eight_lambda_eta q ((q * N : ℝ)⁻¹ • y p.1) (F p.2)
  have galois_action_on_resolvent_eigenvalue : ∀ p, ∀ l ∈ Λ, sqrt_eight_lambda_eta q ((N : ℝ) • l) (G p) = ex (2 * sym (y p.1) l) • G p := fun p l hl => by
    simp only [G]
    conv_rhs => rw [← period p.2 l hl]
    rw [gaussian_shift_composition, gaussian_shift_composition, smul_smul, ← approximation_hypotheses_valuation_definitions.ex_additive_law, add_comm ((N : ℝ) • l), approximation_hypotheses_valuation_definitions.sym_antisymmetric_theta_exponential_symmetry ((N : ℝ) • l), approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry,
      approximation_hypotheses_valuation_definitions.sym_smul_right_theta_exponential_symmetry]
    congr 2
    push_cast
    field_simp
    ring
  have sec : ∀ p, periodic_eigenform_structure (N * δ) Ω q (G p) := fun p => ⟨(c_prime_is_valid p.2).sqrt_eight_lambda_eta h _, fun l => by
    rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul ℝ δ, galois_action_on_resolvent_eigenvalue p _ (exponent l), ← Nat.cast_smul_eq_nsmul ℝ δ,
      show y p.1 = (δ : ℝ)⁻¹ • lattice_span p.1.out from rfl, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_smul_right_theta_exponential_symmetry, inv_mul_cancel_left₀ δ₁,
      approximation_hypotheses_valuation_definitions.sym_of_embed_pair_formula, Complex.ofReal_intCast, complex_exp_two_mul_integer, one_smul]⟩
  have indep : LinearIndependent ℂ G := Fintype.linearIndependent_iff.2 fun c hc => by
    have χ := linear_independent_exponential (Λ := Λ) y fun x x' e => by
      rw [← x.out_eq, ← x'.out_eq]
      exact (QuotientAddGroup.eq.2 (by rwa [AddSubgroup.mem_comap, neg_add_eq_sub, map_sub])).symm
    have zero : ∀ a x, ∑ i, c (x, i) * G (x, i) a = 0 := fun a => Fintype.linearIndependent_iff.1 χ _ (funext fun l => by
      have e := congrArg (ex (q * sym ((N : ℝ) • l.1) a) * ·) (congrFun hc (a + (N : ℝ) • l.1))
      have e' : ∀ p, ex (q * sym ((N : ℝ) • l.1) a) * G p (a + (N : ℝ) • l.1) = ex (2 * sym (y p.1) l) * G p a :=
        fun p => congrFun (galois_action_on_resolvent_eigenvalue p l l.2) a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm (ex _), e',
        Fintype.sum_prod_type, Pi.zero_apply, mul_zero] at e
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc, mul_comm (G _ a),
        Pi.zero_apply] using e)
    rintro ⟨x, i⟩
    refine Fintype.linearIndependent_iff.1 hi (fun i => c (x, i)) (funext fun a => ?_) i
    have e := zero (a - (q * N : ℝ)⁻¹ • y x) x
    simp only [G, sqrt_eight_lambda_eta, sub_add_cancel, mul_left_comm (c _), ← Finset.mul_sum] at e
    simpa using (mul_eq_zero.1 e).resolve_left (approximation_hypotheses_valuation_definitions.exp_complex_nonzero _)
  have count := periodic_eigenform_structure.nat_exp_growth_bound h (hN.mul_right δ) (mul_ne_zero N₀ δ₀) q₀ sec indep
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← AddSubgroup.index, Fintype.card_fin, mul_pow N, ← mul_assoc,
    mul_pow, ← pow_mul, ← index, ← mul_assoc, mul_comm D.index] at count
  exact Nat.le_of_mul_le_mul_right count D₀.bot_lt

theorem relative_index_nonzero_and_bound (δ₀ : δ ≠ 0) (le : Λ ≤ range_of_embedding g) (exponent : ∀ l, δ • lattice_span l ∈ Λ) :
    (range_of_embedding g).relIndex (negation_closed_subgroup Λ) ≠ 0 ∧
      (range_of_embedding g).relIndex (negation_closed_subgroup Λ) ^ 2 ≤ Λ.relIndex (negation_closed_subgroup Λ) := by
  have h₁ := left_ne_zero_of_mul ((relative_index_comap_product δ₀ le exponent).trans_ne (pow_ne_zero _ δ₀))
  have h₂ : Λ.relIndex (range_of_embedding g) ≠ 0 := by
    rw [range_of_embedding, ← AddSubgroup.index_comap]
    refine ne_zero_of_dvd_ne_zero ((nsmul_range_index_eq_delta_pow g δ).trans_ne (pow_ne_zero _ δ₀)) (AddSubgroup.index_dvd_of_le ?_)
    rintro _ ⟨l, rfl⟩
    rw [AddSubgroup.mem_comap, nsmulAddMonoidHom_apply, map_nsmul]
    exact exponent l
  refine ⟨h₁, ?_⟩
  rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ le (lattice_containment_chain le), sq]
  refine Nat.mul_le_mul_right _ ?_
  let := AddSubgroup.fintypeOfIndexNeZero h₁
  let := AddSubgroup.fintypeOfIndexNeZero h₂
  let L := range_of_embedding g
  have χ := linear_independent_exponential (Λ := L) (fun x : negation_closed_subgroup Λ ⧸ L.addSubgroupOf _ => x.out.1) fun x x' e => by
    rw [← x.out_eq, ← x'.out_eq]
    obtain ⟨l, hl⟩ := symplectic_integral_implies_lattice_element fun l => (e _ ⟨l, rfl⟩).elim fun n e => ⟨-n, by
      rw [approximation_hypotheses_valuation_definitions.sym_antisymmetric_theta_exponential_symmetry, Int.cast_neg, ← e]
      rfl⟩
    refine (QuotientAddGroup.eq.2 (AddSubgroup.mem_addSubgroupOf.2 ?_)).symm
    exact ⟨l, by simpa [neg_add_eq_sub] using hl.symm⟩
  have indep : LinearIndependent ℂ fun (x : negation_closed_subgroup Λ ⧸ L.addSubgroupOf _) (z : L ⧸ Λ.addSubgroupOf L) =>
      ex (2 * sym x.out.1 z.out.1) := by
    refine .of_comp (LinearMap.funLeft ℂ ℂ QuotientAddGroup.mk) ?_
    convert χ using 1
    funext x l
    obtain ⟨m, hm⟩ := QuotientAddGroup.mk_out_eq_add (Λ.addSubgroupOf L) l
    obtain ⟨n, hn⟩ := x.out.2 _ m.2
    refine approximation_hypotheses_valuation_definitions.ex_periodic_mod_two n ?_
    rw [hm, AddSubgroup.coe_add, approximation_hypotheses_valuation_definitions.sym_add_right_theta_exponential_symmetry, show sym x.out.1 m.1.1 = n from hn]
    push_cast
    ring
  simpa only [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, AddSubgroup.relIndex, AddSubgroup.index]
    using indep.fintype_card_le_finrank

end matrix_quadratic_forms_2
