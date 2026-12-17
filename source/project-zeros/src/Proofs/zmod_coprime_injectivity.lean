module
public import Proofs.spectral_approximation_main

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.distribution_approximation_estimates.zmod_coprime_injectivity

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.main_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem equiv_preserves_property_zmod_coprime_injectivity {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {X : product_finite_type → Γ} (hX : uniform_random_variable X) (e : Γ ≃ Δ) :
    uniform_random_variable fun o => e (X o) := by
  obtain ⟨⟨I, hI⟩, hp⟩ := hX
  refine ⟨⟨I, fun x y hxy => by simp only [hI hxy]⟩, fun c => ?_⟩
  have h1 : (fun o => e (X o) = c) = fun o => X o = e.symm c := by
    funext o; exact propext (e.eq_symm_apply).symm
  rw [h1, hp, Fintype.card_congr e]

theorem basis_repr_lift_vec_coordinate {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {q : ℕ} (x : vec_mod_q D q)
    (j : D) : b.repr (additive_combinatorics_sieve.Field.lift_vec_to_O b x) j = ((x j).val : ℤ) := by
  rw [additive_combinatorics_sieve.Field.lift_vec_to_O, map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem mod_M_image_of_field_embedding {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {q : ℕ} (M : ℕ)
    (x : vec_mod_q D q) : basis_repr_to_zmod b M (additive_combinatorics_sieve.Field.lift_vec_to_O b x) = fun j => ((x j).val : ZMod M) := by
  funext j
  simp only [basis_repr_to_zmod, basis_repr_lift_vec_coordinate b, Int.cast_natCast]

theorem zmod_coprime_injective {N Q : ℕ} [NeZero (N * Q)] (h_val_integrality : N.Coprime Q) :
    Function.Injective fun x : ZMod (N * Q) => (((x.val : ZMod Q)), ((x.val : ZMod N))) := by
  intro x y hxy
  simp only [Prod.mk.injEq] at hxy
  rw [ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff] at hxy
  have h : x.val ≡ y.val [MOD N * Q] := (Nat.modEq_and_modEq_iff_modEq_mul h_val_integrality).1 ⟨hxy.2, hxy.1⟩
  apply ZMod.val_injective
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  unfold Nat.ModEq at h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h

theorem surjective_lift_composite (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] {q' : ℕ} [NeZero q']
    (full_theorem_hypotheses_bundle : ι → product_finite_type → vec_mod_q E.w.D q') (hU : uniform_random_variable fun o b => full_theorem_hypotheses_bundle b o) (r N : ℕ) [NeZero N]
    (hq : q' = N * E.P ^ r) (hN : N.Coprime E.P) :
    uniform_random_variable fun o => ((fun b => E.lift_to_power r (full_theorem_hypotheses_bundle b) o), fun b => basis_repr_to_zmod (E.w.basis_poly_term 1) N (E.w.twisted_module_map 1 (full_theorem_hypotheses_bundle b) o)) := by
  subst hq
  have h_val_integrality : N.Coprime (E.P ^ r) := Nat.Coprime.pow_right r hN
  let f : (ι → vec_mod_q E.w.D (N * E.P ^ r)) → (ι → vec_mod_q E.w.D (E.P ^ r)) × (ι → vec_mod_q E.w.D N) :=
    fun x => (fun b j => ((x b j).val : ZMod (E.P ^ r)), fun b j => ((x b j).val : ZMod N))
  have hinj : Function.Injective f := by
    intro x y hxy
    simp only [f, Prod.mk.injEq] at hxy
    funext b j
    exact zmod_coprime_injective h_val_integrality (Prod.ext (congrFun (congrFun hxy.1 b) j) (congrFun (congrFun hxy.2 b) j))
  have hcard : Fintype.card (ι → vec_mod_q E.w.D (N * E.P ^ r)) =
      Fintype.card ((ι → vec_mod_q E.w.D (E.P ^ r)) × (ι → vec_mod_q E.w.D N)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ]
    rw [← mul_pow, ← mul_pow, mul_comm (E.P ^ r) N]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩)
  have h := equiv_preserves_property_zmod_coprime_injectivity hU e
  convert h using 2 with o
  simp only [e, Equiv.ofBijective_apply, f, main_structure_spectral_character_approximation.lift_to_power, mod_M_image_of_field_embedding]
