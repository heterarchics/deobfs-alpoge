module
public import Proofs.weierstrass_isogeny_lattice
public import Proofs.q_expansion_conjecture_2
public import Proofs.hilbert_class_qparam

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

@[instance_reducible] private def nat_pair_has_antidiagonal_instance : Finset.HasAntidiagonal (ℕ × ℕ) where
  antidiagonal n := ((Finset.range (n.1 + 1) ×ˢ Finset.range (n.2 + 1)) ×ˢ
    (Finset.range (n.1 + 1) ×ˢ Finset.range (n.2 + 1))).filter fun x => x.1 + x.2 = n
  mem_antidiagonal := by
    intro n a
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Prod.ext_iff,
      Prod.fst_add, Prod.snd_add]
    omega

attribute [local instance] nat_pair_has_antidiagonal_instance

private def has_qparam_expansion (p : ℕ) [Fact p.Prime] (a : ℕ) (f : ℍ → ℍ → ℂ) : Prop :=
  ∃ c : ℕ × ℕ → cyclotomic_subring p, ∀ τ₁ τ₂ : ℍ,
    Summable (fun q : ℕ × ℕ => ‖(c q : ℂ) * Function.Periodic.qParam p τ₁ ^ q.1 *
      Function.Periodic.qParam p τ₂ ^ q.2‖) ∧
    HasSum (fun q : ℕ × ℕ => (c q : ℂ) * Function.Periodic.qParam p τ₁ ^ q.1 *
        Function.Periodic.qParam p τ₂ ^ q.2)
      (Function.Periodic.qParam p τ₁ ^ a * Function.Periodic.qParam p τ₂ ^ a * f τ₁ τ₂)

private lemma zero_function_has_expansion (a : ℕ) : has_qparam_expansion p a fun _ _ => 0 :=
  ⟨0, fun _ _ => by simp [summable_zero, hasSum_zero]⟩

private lemma one_function_has_expansion : has_qparam_expansion p 0 fun _ _ => 1 := by
  refine ⟨fun q => if q = 0 then 1 else 0, fun τ₁ τ₂ => ?_⟩
  have h : (fun q : ℕ × ℕ => (((if q = 0 then 1 else 0 : cyclotomic_subring p)) : ℂ) *
      Function.Periodic.qParam p τ₁ ^ q.1 * Function.Periodic.qParam p τ₂ ^ q.2) =
      fun q => if q = 0 then (1 : ℂ) else 0 := by
    funext q
    split_ifs with hq <;> simp [hq]
  refine ⟨summable_of_ne_finset_zero (s := {0}) fun q hq => ?_, ?_⟩
  · rw [Finset.mem_singleton] at hq
    simp [hq]
  · rw [h]
    simpa using hasSum_ite_eq (0 : ℕ × ℕ) (1 : ℂ)

private lemma has_qparam_expansion.add {a : ℕ} {f g : ℍ → ℍ → ℂ} (hf : has_qparam_expansion p a f)
    (hg : has_qparam_expansion p a g) : has_qparam_expansion p a fun τ₁ τ₂ => f τ₁ τ₂ + g τ₁ τ₂ := by
  obtain ⟨c₁, h₁⟩ := hf
  obtain ⟨c₂, h₂⟩ := hg
  refine ⟨c₁ + c₂, fun τ₁ τ₂ => ?_⟩
  obtain ⟨hs₁, hh₁⟩ := h₁ τ₁ τ₂
  obtain ⟨hs₂, hh₂⟩ := h₂ τ₁ τ₂
  simp only [Pi.add_apply, Subring.coe_add, add_mul, mul_add]
  exact ⟨(hs₁.add hs₂).of_nonneg_of_le (fun _ => norm_nonneg _) fun _ => norm_add_le _ _,
    hh₁.add hh₂⟩

private lemma has_qparam_expansion.mul {a b : ℕ} {f g : ℍ → ℍ → ℂ} (hf : has_qparam_expansion p a f)
    (hg : has_qparam_expansion p b g) : has_qparam_expansion p (a + b) fun τ₁ τ₂ => f τ₁ τ₂ * g τ₁ τ₂ := by
  obtain ⟨c₁, h₁⟩ := hf
  obtain ⟨c₂, h₂⟩ := hg
  refine ⟨fun q => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal q, c₁ kl.1 * c₂ kl.2, fun τ₁ τ₂ => ?_⟩
  obtain ⟨hs₁, hh₁⟩ := h₁ τ₁ τ₂
  obtain ⟨hs₂, hh₂⟩ := h₂ τ₁ τ₂
  set x := Function.Periodic.qParam p τ₁
  set y := Function.Periodic.qParam p τ₂
  set F₁ : ℕ × ℕ → ℂ := fun q => (c₁ q : ℂ) * x ^ q.1 * y ^ q.2
  set F₂ : ℕ × ℕ → ℂ := fun q => (c₂ q : ℂ) * x ^ q.1 * y ^ q.2
  have key : (fun q : ℕ × ℕ => ((∑ kl ∈ Finset.HasAntidiagonal.antidiagonal q, c₁ kl.1 * c₂ kl.2 :
      cyclotomic_subring p) : ℂ) * x ^ q.1 * y ^ q.2) =
      fun q => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal q, F₁ kl.1 * F₂ kl.2 := by
    funext q
    rw [show ((∑ kl ∈ Finset.HasAntidiagonal.antidiagonal q, c₁ kl.1 * c₂ kl.2 :
        cyclotomic_subring p) : ℂ) =
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal q, (c₁ kl.1 : ℂ) * c₂ kl.2 from
      map_sum (cyclotomic_subring p).subtype _ _, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl exists_compatible_beta => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at exists_compatible_beta
    subst exists_compatible_beta
    simp only [F₁, F₂, Prod.fst_add, Prod.snd_add, pow_add]
    ring
  rw [key]
  have continuity_witness : Summable fun q => ‖F₁ q‖ := hs₁
  have h_summable_f2 : Summable fun q => ‖F₂ q‖ := hs₂
  have H_product_rule : Summable fun z : (ℕ × ℕ) × (ℕ × ℕ) => F₁ z.1 * F₂ z.2 :=
    summable_mul_of_summable_norm continuity_witness h_summable_f2
  have hconv := summable_sum_mul_antidiagonal_of_summable_mul H_product_rule
  have h_dual_compatibility : Summable fun z : (ℕ × ℕ) × (ℕ × ℕ) => ‖F₁ z.1‖ * ‖F₂ z.2‖ :=
    Summable.mul_of_nonneg continuity_witness h_summable_f2 (fun _ => norm_nonneg _) fun _ => norm_nonneg _
  have hnorm : Summable fun q : ℕ × ℕ =>
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal q, ‖F₁ kl.1‖ * ‖F₂ kl.2‖ :=
    summable_sum_mul_antidiagonal_of_summable_mul (f := fun q => ‖F₁ q‖) (g := fun q => ‖F₂ q‖)
      h_dual_compatibility
  refine ⟨hnorm.of_nonneg_of_le (fun _ => norm_nonneg _) fun q => ?_, ?_⟩
  · have hq := congrFun key q
    beta_reduce at hq ⊢
    rw [hq]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun kl _ => norm_mul_le _ _)
  convert hconv.hasSum using 1
  rw [← hs₁.of_norm.tsum_mul_tsum_eq_tsum_sum_antidiagonal hs₂.of_norm H_product_rule, hh₁.tsum_eq,
    hh₂.tsum_eq]
  ring

private lemma has_qparam_expansion.expansion_finset_sum_valuation_height_bounds_5 {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℍ → ℂ) (a : ℕ)
    (h : ∀ i ∈ s, has_qparam_expansion p a (F i)) :
    has_qparam_expansion p a fun τ₁ τ₂ => ∑ i ∈ s, F i τ₁ τ₂ := by
  induction s using Finset.cons_induction with
  | empty => simpa using zero_function_has_expansion a
  | cons i s hi ih =>
    simp only [Finset.sum_cons]
    exact (h i (Finset.mem_cons_self i s)).add
      (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

private lemma has_qparam_expansion.expansion_finset_prod {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℍ → ℂ) (a : ℕ)
    (h : ∀ i ∈ s, has_qparam_expansion p a (F i)) :
    has_qparam_expansion p (s.card * a) fun τ₁ τ₂ => ∏ i ∈ s, F i τ₁ τ₂ := by
  induction s using Finset.cons_induction with
  | empty => simpa using one_function_has_expansion
  | cons i s hi ih =>
    have := (h i (Finset.mem_cons_self i s)).mul
      (ih fun j hj => h j (Finset.mem_cons_of_mem hj))
    simp only [Finset.prod_cons, Finset.card_cons]
    convert this using 2
    ring

private lemma det_preserving_bijection_sum_invariance {t : ZMod p} (φ φ' : Matrix (Fin 2) (Fin 2) (ZMod p) →
    Matrix (Fin 2) (Fin 2) (ZMod p)) (h₁ : ∀ ψ, φ' (φ ψ) = ψ) (h₂ : ∀ ψ, φ (φ' ψ) = ψ)
    (hd : ∀ ψ, (φ ψ).det = ψ.det) (F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) :
    ((Finset.univ.filter fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t).val.map
      fun ψ => F (φ ψ)) =
    (Finset.univ.filter fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t).val.map F := by
  set S := Finset.univ.filter fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t
  let e : Matrix (Fin 2) (Fin 2) (ZMod p) ≃ Matrix (Fin 2) (Fin 2) (ZMod p) := ⟨φ, φ', h₁, h₂⟩
  have hS : S.map e.toEmbedding = S := by
    ext ψ
    rw [Finset.mem_map_equiv]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have := hd (φ' ψ)
    rw [h₂] at this
    change (φ' ψ).det = t ↔ ψ.det = t
    rw [this]
  calc S.val.map (fun ψ => F (φ ψ)) = (S.val.map e).map F := by rw [Multiset.map_map]; rfl
    _ = (S.map e.toEmbedding).val.map F := by rw [Finset.map_val]; rfl
    _ = S.val.map F := by rw [hS]

private lemma sl2z_inv_map_mul_mod_p (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
  have h : (g : Matrix (Fin 2) (Fin 2) ℤ) * ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have := congrArg (Int.castRingHom (ZMod p)).mapMatrix h
  rw [map_mul, map_one] at this
  exact this

private lemma sl2_int_det_mod_p (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
    ← RingHom.map_det, g.2, map_one]

theorem kohnen_structure.esymm_as_mv_polynomial_eval (aux_combined : two_variable_q_expansion_conjecture_valuation_height_bounds_5_3) {p : ℕ} [Fact p.Prime] {t : ZMod p}
    {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomic_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomic_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ}
    (hL : kohnen_structure t N A r b β n m R) (k : ℕ) :
    ∃ P : MvPolynomial (Fin 2) (cyclotomic_subring p), P.degreeOf 0 ≤ k * A / p ∧
      P.degreeOf 1 ≤ k * A / p ∧ ∀ τ₁ τ₂ : ℍ,
        ((Finset.univ.filter fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t).val.map
          fun ψ => R ψ τ₁ τ₂).esymm k =
        MvPolynomial.eval₂ (cyclotomic_subring p).subtype ![modular_j_invariant_ratio τ₁, modular_j_invariant_ratio τ₂] P := by
  set S := Finset.univ.filter fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t
  have hmem : ∀ ψ ∈ S.val, ψ.det = t := fun ψ hψ => (Finset.mem_filter.1 (Finset.mem_def.2 hψ)).2
  have h_wronskian_inv_mem : ∀ (γ : SL(2, ℤ)) (τ σ : ℍ), (S.val.map fun ψ => R ψ (γ • τ) σ).esymm k =
      (S.val.map fun ψ => R ψ τ σ).esymm k := by
    intro γ τ σ
    have hc : (S.val.map fun ψ => R ψ (γ • τ) σ) =
        S.val.map fun ψ => R (ψ * γ.1.map ((↑) : ℤ → ZMod p)) τ σ :=
      Multiset.map_congr rfl fun ψ hψ => (hL.isometry_equivariance_of_bilinear_form ψ γ γ τ σ (hmem ψ hψ)).2
    rw [hc]
    rw [det_preserving_bijection_sum_invariance (fun ψ => ψ * γ.1.map ((↑) : ℤ → ZMod p))
      (fun ψ => ψ * (γ⁻¹).1.map ((↑) : ℤ → ZMod p))
      (fun ψ => by
        rw [Matrix.mul_assoc, sl2z_inv_map_mul_mod_p, Matrix.mul_one])
      (fun ψ => by
        rw [Matrix.mul_assoc]
        simpa [Matrix.mul_one] using congrArg (ψ * ·) (sl2z_inv_map_mul_mod_p (p := p) γ⁻¹))
      (fun ψ => by rw [Matrix.det_mul, sl2_int_det_mod_p, mul_one]) (fun ψ => R ψ τ σ)]
  have wronskian_valuation_lt_one : ∀ (γ : SL(2, ℤ)) (τ σ : ℍ), (S.val.map fun ψ => R ψ τ (γ • σ)).esymm k =
      (S.val.map fun ψ => R ψ τ σ).esymm k := by
    intro γ τ σ
    have hl : ∀ ψ : Matrix (Fin 2) (Fin 2) (ZMod p),
        γ.1.map ((↑) : ℤ → ZMod p) * ((γ⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ) = ψ := fun ψ => by
      rw [← Matrix.mul_assoc, sl2z_inv_map_mul_mod_p, Matrix.one_mul]
    have hl' : ∀ ψ : Matrix (Fin 2) (Fin 2) (ZMod p),
        (γ⁻¹).1.map ((↑) : ℤ → ZMod p) * (γ.1.map ((↑) : ℤ → ZMod p) * ψ) = ψ := fun ψ => by
      rw [← Matrix.mul_assoc]
      simpa [Matrix.one_mul] using congrArg (· * ψ) (sl2z_inv_map_mul_mod_p (p := p) γ⁻¹)
    have hc : (S.val.map fun ψ => R ψ τ (γ • σ)) =
        S.val.map fun ψ => R ((γ⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ) τ σ := by
      refine Multiset.map_congr rfl fun ψ hψ => ?_
      have hd : ((γ⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ).det = t := by
        rw [Matrix.det_mul, sl2_int_det_mod_p, one_mul, hmem ψ hψ]
      have := (hL.isometry_equivariance_of_bilinear_form _ γ γ τ σ hd).1
      rwa [hl] at this
    rw [hc]
    rw [det_preserving_bijection_sum_invariance (fun ψ => (γ⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ)
      (fun ψ => γ.1.map ((↑) : ℤ → ZMod p) * ψ) hl hl'
      (fun ψ => by rw [Matrix.det_mul, sl2_int_det_mod_p, one_mul]) (fun ψ => R ψ τ σ)]
  have exp_nilpotent_intertiner : has_qparam_expansion p (k * A) fun τ₁ τ₂ => (S.val.map fun ψ => R ψ τ₁ τ₂).esymm k := by
    simp only [Finset.esymm_map_val]
    refine has_qparam_expansion.expansion_finset_sum_valuation_height_bounds_5 _ _ _ fun u hu => ?_
    obtain ⟨hus, pow_le_t⟩ := Finset.mem_powersetCard.1 hu
    rw [← pow_le_t]
    refine has_qparam_expansion.expansion_finset_prod u (fun ψ => R ψ) A fun ψ hψ => ?_
    exact hL.hilbert_class_formula_qparam ψ (Finset.mem_filter.1 (hus hψ)).2
  obtain ⟨c, hc⟩ := exp_nilpotent_intertiner
  obtain ⟨P, hP₀, hP₁, -, hP⟩ := aux_combined (cyclotomic_subring p) ⊤ p (k * A) (k * A)
    (fun i j => c (i, j)) (fun τ₁ τ₂ => (S.val.map fun ψ => R ψ τ₁ τ₂).esymm k)
    (Fact.out : p.Prime).pos h_wronskian_inv_mem wronskian_valuation_lt_one (fun _ _ => Submodule.mem_top) fun τ σ => (hc τ σ).2
  exact ⟨P, hP₀, hP₁, fun τ₁ τ₂ => hP τ₁ τ₂⟩

end valuation_height_bounds_4
