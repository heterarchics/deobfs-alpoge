import Proofs.transcendence_basis_transfer_2

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.valuation_approximation_main.degree_bound_structure
open IntermediateField transcendence_bounded_freeness.dual_pair_separation.J Submodule
open Set (range range_subset_iff)
open Fintype (card)

variable {k F K S β σ κ : Type} [Field k] [Field F] [Field K] [Field S] [Algebra F K] {l : ℕ} {V : Submodule F K} {X : K} {e : Fin l → K}

theorem rel_mul_pow_lift (hX : X ∈ V) (he : ∀ j, X * e j ∈ V) (ν : Fin l → ℕ) {n : ℕ} (h : ∑ j, ν j ≤ n) : (∏ j, e j ^ ν j) * X ^ n ∈ V ^ n := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
  have p : ∀ s : Finset (Fin l), ∏ j ∈ s, (X * e j) ^ ν j ∈ V ^ ∑ j ∈ s, ν j := fun s => by
    induction s using Finset.cons_induction with
    | empty => simpa using one_le.1 (le_refl (1 : Submodule F K))
    | cons a s n ih =>
      rw [Finset.prod_cons, Finset.sum_cons, pow_add]
      exact mul_mem_mul (pow_mem_pow _ (he a) _) ih
  have t := mul_mem_mul (p Finset.univ) (pow_mem_pow _ hX q)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at t
  rw [pow_add, pow_add, ← mul_assoc, mul_comm _ (X ^ ∑ j, ν j)]
  exact t

def total_rank_sum (hX : X ∈ V) (he : ∀ j, X * e j ∈ V) : Subalgebra F K where
  carrier := {z | ∃ (n : ℕ) (ν : Fin l → ℕ), z * ((∏ j, e j ^ ν j) * X ^ n) ∈ V ^ n}
  mul_mem' := fun {a b} ⟨n, ν, p⟩ ⟨n', ν', q⟩ => ⟨n + n', ν + ν', by
    rw [pow_add V]
    convert mul_mem_mul p q using 1
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    ring⟩
  add_mem' := fun {a b} ⟨n, ν, p⟩ ⟨n', ν', q⟩ => ⟨n + (n' + ∑ j, ν j + ∑ j, ν' j), ν + ν', by
    have s := mul_mem_mul p (rel_mul_pow_lift hX he ν' (n := n' + ∑ j, ν j + ∑ j, ν' j) (by omega))
    have t := mul_mem_mul q (rel_mul_pow_lift hX he ν (n := n + ∑ j, ν j + ∑ j, ν' j) (by omega))
    rw [← pow_add V] at s t
    rw [show n' + (n + ∑ j, ν j + ∑ j, ν' j) = n + (n' + ∑ j, ν j + ∑ j, ν' j) by omega] at t
    convert add_mem s t using 1
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    ring⟩
  algebraMap_mem' c := ⟨0, 0, by simpa using algebraMap_mem (A := K) c⟩

theorem mvPoly_from_coeff_function (hX : X ∈ V) (he : ∀ j, X * e j ∈ V) (e0 : ∀ j, e j ≠ 0) (A : Fin l → ℤ) : ∏ j, e j ^ A j ∈ total_rank_sum hX he := prod_mem fun j _ => by
  obtain ⟨n, h | h⟩ := (A j).eq_nat_or_neg
  · rw [h, zpow_natCast]
    exact pow_mem (show e j ∈ total_rank_sum hX he from ⟨1, 0, by simpa [mul_comm] using he j⟩) _
  · rw [h, zpow_neg, zpow_natCast, ← inv_pow]
    refine pow_mem (show (e j)⁻¹ ∈ total_rank_sum hX he from ⟨0, Pi.single j 1, ?_⟩) _
    rw [Finset.prod_eq_single j (fun b _ n => by simp [n]) (by simp)]
    simpa [e0 j] using one_le.1 (le_refl (1 : Submodule F K))

theorem delta_quadratic_membership {ι : Type} {x : ι → K} (schwarz_form_and_metric_smoothness : X ≠ 0) (o : 1 ∈ range x) (top : adjoin F (range x) = ⊤) (R : Subalgebra F K) (h : ∀ i, x i / X ∈ R) (b : K) :
    ∃ p ∈ R, ∃ q ∈ R, b = p / q := by
  obtain ⟨i₀, o⟩ := o
  have t : adjoin F (range x) ≤ adjoin F (range fun i => x i / X) := adjoin_le_iff.2 (range_subset_iff.2 fun i => by
    have := div_mem (subset_adjoin F (range fun i => x i / X) ⟨i, rfl⟩) (subset_adjoin F (range fun i => x i / X) ⟨i₀, rfl⟩)
    simpa [o, schwarz_form_and_metric_smoothness] using this)
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_range_iff _ _ b).1 (t (top.ge trivial))
  have m : ∀ p : MvPolynomial ι F, MvPolynomial.aeval (fun i => x i / X) p ∈ R := fun p =>
    Algebra.adjoin_le (range_subset_iff.2 h) ((Algebra.adjoin_range_eq_range_aeval F _).ge ⟨p, rfl⟩)
  exact ⟨_, m p, _, m q, rfl⟩

theorem transcendence_basis_ratio_clearing [Algebra k K] {ι : Type} {u : ι → K} (tb : IsTranscendenceBasis k u) (R : Subalgebra k K) (h : ∀ i, u i ∈ R) {p q : K} (hp : p ∈ R)
    (hq : q ∈ R) : ∃ P ≠ (0 : MvPolynomial ι k), MvPolynomial.aeval u P * (p / q) ∈ R := by
  by_cases z : q = 0
  · exact ⟨1, one_ne_zero, by rw [z, div_zero, mul_zero]; exact zero_mem R⟩
  obtain ⟨t, ht, ⟨_, m⟩, poly_f, scaled_lambda⟩ := (tb.isAlgebraic.1 q).exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero z)
  obtain ⟨P, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval k u).le m
  refine ⟨P, fun n => poly_f (Subtype.ext (by simp [n])), ?_⟩
  rw [← show q * t = MvPolynomial.aeval u P from scaled_lambda, mul_right_comm, mul_div_cancel₀ _ z]
  refine mul_mem hp ?_
  clear scaled_lambda
  induction ht using Algebra.adjoin_induction with
  | mem x hx => exact hx ▸ hq
  | algebraMap r => exact Algebra.adjoin_le (range_subset_iff.2 h) r.2
  | add x y _ _ a b => exact add_mem a b
  | mul x y _ _ a b => exact mul_mem a b

variable [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

theorem derivation_preserves_transcendence_basis [CharZero F] {y h : κ → K} {D : κ → Derivation F K K} (tb : IsTranscendenceBasis F y) (n : wronskian_det_derivation_valuation_bounds_6 D h ≠ 0) : IsTranscendenceBasis F h := by
  have c : ∀ a (P : MvPolynomial κ F), D a (MvPolynomial.aeval h P) = ∑ i, D a (h i) * MvPolynomial.aeval h (MvPolynomial.pderiv i P) := fun a P => by
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
    | mul_X p j hp =>
      simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, hp, map_add, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
      rw [Finset.sum_eq_single j (fun b _ n => by simp [MvPolynomial.pderiv_X_of_ne n.symm]) (by simp)]
      simp [mul_comm]
  refine (algebraicIndependent_iff.2 fun P z => by_contra fun p => RingHom.ker_ne_top (MvPolynomial.aeval (R := F) h)
    (weighted_family_from_matrix_and_coefficients (fun i Q m => ?_) z p)).isTranscendenceBasis_of_trdeg_le_of_finite tb.cardinalMk_eq_trdeg.ge
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero n (v := fun i => MvPolynomial.aeval h (MvPolynomial.pderiv i Q))
    (funext fun a => (c a Q).symm.trans (by rw [RingHom.mem_ker.1 m, map_zero]; rfl))) i

theorem component_eval_map (M : Matrix (β ⊕ σ) (β ⊕ σ) S) (h : ∀ a b, M a (.inl b) = if a = .inl b then 1 else 0) : M.det = M.toBlocks₂₂.det := by
  have a : M.toBlocks₁₁ = 1 := Matrix.ext fun a b => (h _ _).trans (by simp [Matrix.one_apply])
  have b : M.toBlocks₂₁ = 0 := Matrix.ext fun a b => (h _ _).trans (by simp)
  conv_lhs => rw [← M.fromBlocks_toBlocks, a, b, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

variable [Algebra k S]

theorem jacobian_of_scaled_basis {d : σ → Derivation k S S} {z : σ → S} (du : ∀ a b, d a (z b) = if a = b then 1 else 0) {u : S} (u0 : u ≠ 0) :
    derivative_matrix_determinant (d ·) (fun o => u * o.elim 1 z) = u ^ (card σ + 1) := by
  let N : Matrix (Option σ) (Option σ) S := .of fun a b => a.elim (b.elim 1 z) fun a => d a (b.elim 1 z)
  have n : N.det = 1 := by
    rw [← Matrix.det_transpose, ← Matrix.det_one (n := Option σ)]
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const (·.elim 0 z) none rfl fun a b => ?_
    cases a <;> cases b <;> simp [N, du, Matrix.one_apply, eq_comm]
  refine (Matrix.det_eq_of_forall_row_eq_smul_add_const (B := u • N) (·.elim 0 fun a => d a u / u) none rfl fun a b => ?_).trans
    (by rw [Matrix.det_smul, n, mul_one, Fintype.card_option])
  cases a with
  | none => simp [N]
  | some a =>
    simp only [N, Matrix.of_apply, Option.elim_some, Option.elim_none, Matrix.smul_apply, smul_eq_mul, Derivation.leibniz]
    field_simp

variable [CharZero k] [Algebra k F] [Algebra k K] [Algebra K S] [Algebra F S] [IsScalarTower k F K] [IsScalarTower k K S] [IsScalarTower F K S]
  {s : β → F} {ξ : σ → S} {y : κ → K} {D : κ → Derivation F K K} {Δ : β ⊕ σ ⊕ κ → Derivation k S S} (tb : IsTranscendenceBasis k s) (f : tangent_space_structure y D)
  (g : tangent_space_structure (Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap K S ∘ y))) Δ)

theorem rational_expression_rearrangement {m A A' : ℕ} (hA : A = m + A' + 1) {z : S} (z0 : z ≠ 0) (s₀ s₁ ρ ρ' E a u u' X₁ X₂ X₃ v Ξ Y P H J : S) :
    s₀ * (ρ ^ m * ρ' * (E * (a ^ A * (u * u'))) * (X₁ * X₂ * X₃) * v * (Ξ * z * Y ^ A)) * P / (s₁ * (z * H)) * J =
      s₀ / s₁ * ((ρ * (a * Y)) ^ m * (ρ' * (v * (E * H⁻¹ * (P * (J * X₁)) * (u * X₂) * (u' * X₃)))) * (a * Y) ^ A' * (a * Y * Ξ)) := by
  rw [hA, div_eq_mul_inv, mul_inv, mul_inv, div_eq_mul_inv]
  generalize s₁⁻¹ = s₁
  generalize H⁻¹ = H
  refine Eq.trans ?_ ((congrArg (_ * ·) (mul_inv_cancel₀ z0)).trans (mul_one _))
  generalize z⁻¹ = z'
  simp only [pow_add, mul_pow, pow_one]
  ac_rfl

omit [CharZero k] [Algebra k F] [IsScalarTower k F K] in
theorem multi_poly_index_map (s : β → F) (ξ : σ → S) (h : κ → K) (P : MvPolynomial (β ⊕ κ) k) (γ : β ⊕ κ →₀ ℕ) (m : γ ∈ P.support) :
    ∃ P' : MvPolynomial (β ⊕ σ ⊕ κ) k, ∃ γ' ∈ P'.support, MvPolynomial.aeval (Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap K S ∘ h))) P' =
      algebraMap K S (MvPolynomial.aeval (Sum.elim (algebraMap F K ∘ s) h) P) ∧
      ∏ i, Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap K S ∘ h)) i ^ (γ' i + 1) =
        algebraMap F S (∏ b, s b ^ (γ (.inl b) + 1)) * ((∏ i, ξ i) * algebraMap K S (∏ i, h i ^ (γ (.inr i) + 1))) := by
  let j : β ⊕ κ ↪ β ⊕ σ ⊕ κ := ⟨Sum.map id .inr, Function.injective_id.sumMap Sum.inr_injective⟩
  refine ⟨MvPolynomial.rename j P, γ.embDomain j, ?_, ?_, ?_⟩
  · rw [MvPolynomial.mem_support_iff, Finsupp.embDomain_eq_mapDomain, MvPolynomial.coeff_rename_mapDomain _ j.injective]
    exact MvPolynomial.mem_support_iff.1 m
  · have e : Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap K S ∘ h)) ∘ j = algebraMap K S ∘ Sum.elim (algebraMap F K ∘ s) h := funext fun i => by
      cases i with
      | inl b => exact IsScalarTower.algebraMap_apply F K S _
      | inr b => rfl
    rw [MvPolynomial.aeval_rename, e, MvPolynomial.aeval_algebraMap_apply]
  · have a1 : ∀ b, γ.embDomain j (.inl b) = γ (.inl b) := fun b => Finsupp.embDomain_apply_self j γ (Sum.inl b)
    have a2 : ∀ b, γ.embDomain j (.inr (.inr b)) = γ (.inr b) := fun b => Finsupp.embDomain_apply_self j γ (Sum.inr b)
    have a3 : ∀ b, γ.embDomain j (.inr (.inl b)) = 0 := fun b => Finsupp.notMem_support_iff.1 fun m => by
      obtain ⟨i, -, e⟩ := Finset.mem_map.1 m
      cases i with
      | inl b => exact Sum.inl_ne_inr e
      | inr b => exact Sum.inr_ne_inl (Sum.inr_injective e)
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, a1, a2, a3, map_prod, map_pow, zero_add, pow_one]

include tb f g

theorem jacobian_compatibility_under_map (h : κ → K) : wronskian_det_derivation_valuation_bounds_6 Δ (Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap K S ∘ h))) = algebraMap K S (wronskian_det_derivation_valuation_bounds_6 D h) := by
  have := (transcendence_basis_glue tb f.tb).isAlgebraic_field
  have := char_zero_extension k (adjoin k (range (Sum.elim (algebraMap F K ∘ s) y)))
  have component_2 : ∀ i a, Δ (.inr (.inr i)) (algebraMap K S a) = algebraMap K S (D i a) := fun i a =>
    sub_eq_zero.1 (derivation_vanishes_on_separable_extension ((Δ (.inr (.inr i))).compAlgebraMap K - (Algebra.linearMap K S).compDer ((D i).restrictScalars k))
      (range (Sum.elim (algebraMap F K ∘ s) y)) (by
        rintro _ ⟨b | b, rfl⟩
        · refine sub_eq_zero.2 (show Δ _ (algebraMap K S (algebraMap F K (s b))) = algebraMap K S (D i (algebraMap F K (s b))) from ?_)
          rw [← IsScalarTower.algebraMap_apply, Derivation.map_algebraMap, map_zero]
          exact (g.dual _ (.inl b)).trans (by simp)
        · refine sub_eq_zero.2 (show Δ _ (algebraMap K S (y b)) = algebraMap K S (D i (y b)) from ?_)
          rw [f.dual]
          exact (g.dual _ (.inr (.inr b))).trans (by simp)) a)
  rw [wronskian_det_derivation_valuation_bounds_6, component_eval_map _ fun a b => g.dual a (.inl b), component_eval_map _ fun a b => (g.dual (.inr a) (.inr (.inl b))).trans (by simp), wronskian_det_derivation_valuation_bounds_6, RingHom.map_det]
  exact congrArg _ (Matrix.ext fun a b => component_2 a _)

set_option maxHeartbeats 1000000 in
theorem main_valuation_bound_localized_subalgebra_jacobian {ι : Type} {x : ι → K} (hV : ∀ u ∈ range x, u ∈ V) {Ψ : ℕ → ℕ → Submodule F S} (one : 1 ∈ Ψ 0 0) (mul : ∀ w c w' c', Ψ w c * Ψ w' c' ≤ Ψ (w + w') (c + c'))
    (hw : ∀ w c f, (∀ o, f o ∈ Ψ w c) → derivative_matrix_determinant (Δ <| .inr ·) f ∈ Ψ ((card (σ ⊕ κ) + 1) * w + 1) ((card (σ ⊕ κ) + 1) * c))
    (ext : ∀ (v : β ⊕ σ ⊕ κ → S) (P : MvPolynomial (β ⊕ σ ⊕ κ) k) g n r w c, wronskian_det_derivation_valuation_bounds_6 Δ v ≠ 0 → 0 < n → r % n = 1 % n → ∀ γ ∈ P.support,
      (g * ∏ i, v i) ^ n ∈ Ψ (n * w) (n * c) → (g * ∏ i, v i) ^ r * MvPolynomial.aeval v P / (∏ i, v i ^ (γ i + 1)) * wronskian_det_derivation_valuation_bounds_6 Δ v ∈ Ψ (r * w + 1) (r * c) →
        g * wronskian_det_derivation_valuation_bounds_6 Δ v ∈ Ψ (w + 1) c)
    (sub : insert 1 (range y) ⊆ range x) (top : adjoin F (range x) = ⊤) (schwarz_form_and_metric_smoothness : X ≠ 0) (e0 : ∀ j, e j ≠ 0) (zero_constant_coeff_in_span_vars : X ∈ range x) (membership_predicate_from_set_family : ∀ j, X * e j ∈ range x)
    {δ : Fin l → ℤ} {h : κ → K} (hh : ∀ i, ∃ A : Fin l → ℤ, h i = ∏ j, e j ^ A j) (eisenstein_lambert_series : wronskian_det_derivation_valuation_bounds_6 D h ≠ 0) {lam W w c c₀ : ℕ} {ρ : K} (trivial_type_class : 0 < W)
    (main_bounded_result : ∀ γ : σ → ℕ, (∀ i, γ i ≤ 2 * W + 1) → algebraMap K S (∏ j, e j ^ δ j) * ∏ i, ξ i ^ γ i ∈ Ψ (lam * W) 0)
    (hρ : ∀ v ∈ V ^ (c + l + 1), algebraMap K S (ρ * v) ∈ Ψ w c₀) (γ : σ → ℕ) (hγ : ∀ i, γ i ≤ 1) (v : K) (fatou_component : v ∈ V ^ c) :
    algebraMap K S (ρ * (∏ j, e j ^ (δ j / W)) * ((∏ j, e j) * wronskian_det_derivation_valuation_bounds_6 D h / ∏ i, h i) * X ^ (l + 1) * v) * ∏ i, ξ i ^ γ i ∈ Ψ (w + lam + 1) c₀ := by
  have := char_zero_extension k F
  have convolution_shift_identity_witt_vector_measure : ∀ {a b w c w' c'}, a ∈ Ψ w c → b ∈ Ψ w' c' → a * b ∈ Ψ (w + w') (c + c') := fun p q => mul _ _ _ _ (mul_mem_mul p q)
  have joint_filter : ∀ (t : F) {a w c w' c'}, a ∈ Ψ w c → w = w' → c = c' → algebraMap F S t * a ∈ Ψ w' c' := fun t a _ _ _ _ p q r =>
    q ▸ r ▸ Algebra.smul_def t a ▸ smul_mem _ t p
  have power_2 : ∀ {a w c} (n : ℕ), a ∈ Ψ w c → a ^ n ∈ Ψ (n * w) (n * c) := fun n p => by
    induction n with
    | zero => simpa using one
    | succ n ih =>
      rw [_root_.pow_succ, add_one_mul, add_one_mul]
      exact convolution_shift_identity_witt_vector_measure ih p
  have flat_energy : ∀ n : ℕ, ∀ v ∈ V ^ (n * (c + l + 1)), algebraMap K S (ρ ^ n * v) ∈ Ψ (n * w) (n * c₀) := fun n => by
    induction n with
    | zero =>
      intro v m
      rw [zero_mul, _root_.pow_zero] at m
      obtain ⟨t, rfl⟩ := mem_one.1 m
      rw [_root_.pow_zero, one_mul, ← IsScalarTower.algebraMap_apply, ← mul_one (algebraMap F S t)]
      exact joint_filter t one (zero_mul _).symm (zero_mul _).symm
    | succ n ih =>
      intro v m
      rw [add_one_mul, pow_add] at m
      rw [add_one_mul, add_one_mul]
      refine Submodule.mul_induction_on m (fun a p b q => ?_) fun a b p q => by rw [mul_add, map_add]; exact add_mem p q
      rw [_root_.pow_succ, mul_mul_mul_comm, map_mul]
      exact convolution_shift_identity_witt_vector_measure (ih a p) (hρ b q)
  have hX : X ∈ V := hV _ zero_constant_coeff_in_span_vars
  have he : ∀ j, X * e j ∈ V := fun j => hV _ (membership_predicate_from_set_family j)
  have x1 : ∀ u ∈ insert 1 (range y), algebraMap K S (ρ * u) ∈ Ψ w c₀ := fun u m => hρ u (by
    have := mul_mem_mul (pow_mem_pow V (hV _ (sub (.inl rfl))) (c + l)) (hV _ (sub m))
    rwa [one_pow, one_mul, ← _root_.pow_succ] at this)
  have hε : ∀ j, ∃ ε : ℕ, 1 ≤ ε ∧ ε ≤ W ∧ (e j ^ (δ j / W) * e j) ^ W = e j ^ δ j * e j ^ ε := fun j => by
    have p := Int.emod_nonneg (δ j) (Int.natCast_ne_zero.2 trivial_type_class.ne')
    have q := Int.emod_lt_of_pos (δ j) (Int.natCast_pos.2 trivial_type_class)
    refine ⟨(W - δ j % W).toNat, by omega, by omega, ?_⟩
    rw [← zpow_add_one₀ (e0 j), ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (e0 j), Int.toNat_of_nonneg (by omega)]
    congr 1
    linear_combination Int.ediv_mul_add_emod (δ j) W
  choose ε h_radius_2 h_eps_prop hε using hε
  have hE : ((∏ j, e j ^ (δ j / W)) * ∏ j, e j) ^ W = (∏ j, e j ^ δ j) * ∏ j, e j ^ ε j := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ => hε j
  have E_in_algebra : (∏ j, e j ^ (δ j / W)) * ∏ j, e j ∈ total_rank_sum hX he := mul_mem (mvPoly_from_coeff_function hX he e0 _) (by simpa using mvPoly_from_coeff_function hX he e0 1)
  have h0 : ∀ i, h i ≠ 0 ∧ h i ∈ total_rank_sum hX he ∧ (h i)⁻¹ ∈ total_rank_sum hX he := fun i => by
    obtain ⟨A, q⟩ := hh i
    rw [q]
    exact ⟨Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (e0 j), mvPoly_from_coeff_function hX he e0 A, by simpa using mvPoly_from_coeff_function hX he e0 (-A)⟩
  have morphism_evaluation_at_points : ∀ γ' : σ → ℕ, (∀ i, γ' i ≤ 1) →
      algebraMap K S (∏ j, e j ^ δ j) * ((∏ i, ξ i ^ γ i) * ∏ i, ξ i) ^ W * ∏ i, ξ i ^ γ' i ∈ Ψ (lam * W) 0 := fun γ' p => by
    have := main_bounded_result (fun i => (γ i + 1) * W + γ' i) fun i => add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ (hγ i))) (p i)
    simp only [pow_add, pow_mul, pow_one, Finset.prod_mul_distrib, Finset.prod_pow] at this
    rwa [mul_assoc]
  have edge_valuation_dichotomy := morphism_evaluation_at_points 0 fun _ => zero_le_one
  have quotient_eval_jacobian_determinant := fun i => morphism_evaluation_at_points (Pi.single i 1) fun j => by by_cases q : j = i <;> simp [q]
  have flattening_exists := morphism_evaluation_at_points γ hγ
  simp only [Pi.zero_apply, _root_.pow_zero, Finset.prod_const_one, mul_one] at edge_valuation_dichotomy
  have s1 : ∀ i, ∏ j, ξ j ^ Pi.single (M := fun _ => ℕ) i 1 j = ξ i := fun i => by
    rw [Finset.prod_eq_single i (fun b _ n => by simp [n]) (by simp), Pi.single_eq_same, pow_one]
  simp only [s1] at quotient_eval_jacobian_determinant
  have h_k_witness : ∏ i, ξ i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => g.tb.1.ne_zero (.inr (.inl i))
  rw [show ρ * (∏ j, e j ^ (δ j / W)) * ((∏ j, e j) * wronskian_det_derivation_valuation_bounds_6 D h / ∏ i, h i) * X ^ (l + 1) * v =
    ρ * ((∏ j, e j ^ (δ j / W)) * ∏ j, e j) * X ^ (l + 1) * v / (∏ i, h i) * wronskian_det_derivation_valuation_bounds_6 D h by ring, map_mul, mul_right_comm, ← jacobian_compatibility_under_map tb f g h]
  generalize (∏ j, e j ^ (δ j / W)) * ∏ j, e j = E at hE E_in_algebra
  generalize ∏ j, e j ^ δ j = a at hE edge_valuation_dichotomy quotient_eval_jacobian_determinant flattening_exists
  generalize ∏ i, ξ i ^ γ i = Ξ at edge_valuation_dichotomy quotient_eval_jacobian_determinant flattening_exists
  clear morphism_evaluation_at_points main_bounded_result hε hγ
  generalize hY : (Ξ * ∏ i, ξ i) ^ W = Y at edge_valuation_dichotomy quotient_eval_jacobian_determinant flattening_exists
  have η : (algebraMap K S ρ * (algebraMap K S a * Y)) ^ (card (σ ⊕ κ) + 1) ∈
      Ψ ((card (σ ⊕ κ) + 1) * (w + lam * W) + 1) ((card (σ ⊕ κ) + 1) * (c₀ + 0)) := by
    by_cases u0 : algebraMap K S ρ * (algebraMap K S a * Y) = 0
    · rw [u0, zero_pow (Nat.succ_ne_zero _)]
      exact zero_mem _
    rw [← jacobian_of_scaled_basis (d := fun i => Δ (.inr i)) (z := Sum.elim ξ (algebraMap K S ∘ y)) (fun a b => (g.dual (.inr a) (.inr b)).trans (by simp)) u0]
    refine hw _ _ _ fun o => ?_
    have t := x1 1 (.inl rfl)
    rw [mul_one] at t
    rcases o with _ | i | i
    · simpa using convolution_shift_identity_witt_vector_measure t edge_valuation_dichotomy
    · simpa [mul_assoc] using convolution_shift_identity_witt_vector_measure t (quotient_eval_jacobian_determinant i)
    · simpa [mul_right_comm] using convolution_shift_identity_witt_vector_measure (x1 _ (.inr ⟨i, rfl⟩)) edge_valuation_dichotomy
  have η' := power_2 (lam + 1) η
  rw [← pow_mul] at η'
  generalize card (σ ⊕ κ) + 1 = N at η'
  obtain ⟨p, hp, q, hq, e1⟩ := delta_quadratic_membership schwarz_form_and_metric_smoothness (sub (.inl rfl)) top (total_rank_sum hX he) (fun i => ⟨1, 0, by simpa [schwarz_form_and_metric_smoothness] using hV _ ⟨i, rfl⟩⟩)
    (wronskian_det_derivation_valuation_bounds_6 D h * X ^ (N * (lam + 1) * (c + l + 1)))
  obtain ⟨P, P0, hP⟩ := transcendence_basis_ratio_clearing (transcendence_basis_glue tb (derivation_preserves_transcendence_basis f.tb eisenstein_lambert_series)) ((total_rank_sum hX he).restrictScalars k) (by
    rintro (b | i)
    exacts [(total_rank_sum hX he).algebraMap_mem _, (h0 i).2.1]) hp hq
  obtain ⟨γ₀, m₀⟩ := MvPolynomial.support_nonempty.2 P0
  rw [← e1] at hP
  obtain ⟨n, ν, hz⟩ := mul_mem (mul_mem E_in_algebra (prod_mem fun i (_ : i ∈ Finset.univ) => pow_mem (h0 i).2.2 (γ₀ (.inr i) + 1))) hP
  simp only [inv_pow, Finset.prod_inv_distrib] at hz
  obtain ⟨P', γ', m', bounded_isotropic_set_cardinality, pair_five_eq_inv⟩ := multi_poly_index_map s ξ h P γ₀ m₀
  obtain ⟨A', hA'⟩ : ∃ A', A' = n + ∑ j, ν j + N * (lam + 1) * (c + l + 1) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = N * (lam + 1) + A' + 1 := ⟨_, rfl⟩
  have galois_orbit_finiteness_3 : A ≤ W * A := Nat.le_mul_of_pos_left _ trivial_type_class
  obtain ⟨r', hr⟩ := Nat.exists_eq_add_of_le (show N * (lam + 1) ≤ 1 + W * A by omega)
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show N * (lam + 1) * (c + l + 1) + n + l * (W * A) ≤ (l + 1) * (1 + W * A) by
    rw [add_one_mul, mul_add l]
    omega)
  have gauss_valuation_gauss_valuation_construction_2 : algebraMap K S (ρ * E * X ^ (l + 1) * v / ∏ i, h i) * Ξ * ∏ i, Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap K S ∘ h)) i =
      algebraMap F S (∏ b, s b) * (algebraMap K S (ρ * E * X ^ (l + 1) * v) * (Ξ * ∏ i, ξ i)) := by
    have : algebraMap K S (∏ i, h i) ≠ 0 := (_root_.map_ne_zero _).2 (Finset.prod_ne_zero_iff.2 fun i _ => (h0 i).1)
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, ← map_prod, map_div₀]
    field_simp
  refine ext _ P' _ W (1 + W * A) _ _ ((jacobian_compatibility_under_map tb f g h).trans_ne ((_root_.map_ne_zero _).2 eisenstein_lambert_series)) trivial_type_class
    (Nat.add_mul_mod_self_left _ _ _) γ' m' ?_ ?_
  · have m := mul_mem_mul (rel_mul_pow_lift hX he ε (n := (l + 1) * W) ((Finset.sum_le_card_nsmul _ _ _ fun j _ => h_eps_prop j).trans (by
      rw [Finset.card_fin, smul_eq_mul, add_one_mul]
      omega))) (pow_mem_pow _ fatou_component W)
    rw [← pow_mul, ← pow_add, show (l + 1) * W + c * W = W * (c + l + 1) by ring] at m
    convert joint_filter ((∏ b, s b) ^ W) (convolution_shift_identity_witt_vector_measure (flat_energy W _ m) edge_valuation_dichotomy) (w' := W * (w + lam)) (c' := W * c₀) (by ring) rfl using 1
    rw [gauss_valuation_gauss_valuation_construction_2, mul_pow, mul_pow, hY, ← map_pow, ← map_pow, mul_pow, mul_pow, mul_pow, hE, ← pow_mul]
    simp only [map_mul]
    ring
  have nu_nonzero_parabolic : ∀ j, ν j ≤ ε j * A := fun j => (Finset.single_le_sum (f := ν) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
    (le_trans (by omega) (Nat.le_mul_of_pos_left _ (h_radius_2 j)))
  have m := mul_mem_mul (pow_mem_pow _ fatou_component (1 + W * A)) (mul_mem_mul hz (rel_mul_pow_lift hX he (fun j => ε j * A - ν j) (n := l * (W * A) + t)
    ((Finset.sum_le_card_nsmul _ _ (W * A) fun j _ => (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (h_eps_prop j))).trans (by
      rw [Finset.card_fin, smul_eq_mul]
      omega))))
  rw [← pow_mul, ← pow_add, ← pow_add, show c * (1 + W * A) + (n + (l * (W * A) + t)) = r' * (c + l + 1) by
    zify at hr ht ⊢
    linear_combination (c + l + 1 : ℤ) * hr - ht] at m
  have large_exponent_constant : E ^ (1 + W * A) = E * (a ^ A * ((∏ j, e j ^ ν j) * ∏ j, e j ^ (ε j * A - ν j))) := by
    rw [pow_add, pow_one, pow_mul, hE, mul_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact congrArg _ (congrArg _ (Finset.prod_congr rfl fun j _ => by rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' (nu_nonzero_parabolic j)]))
  have degree_formula_local_embedding_approximation : (X ^ (l + 1)) ^ (1 + W * A) = X ^ (N * (lam + 1) * (c + l + 1)) * X ^ n * X ^ (l * (W * A) + t) := by
    rw [← pow_mul, ht, ← pow_add, ← pow_add, add_assoc _ _ t]
  have unit_shift_lemma : ρ ^ (1 + W * A) = ρ ^ (N * (lam + 1)) * ρ ^ r' := by rw [hr, pow_add]
  have pair_four_eq_neg : (Ξ * ∏ i, ξ i) ^ (1 + W * A) = Ξ * (∏ i, ξ i) * Y ^ A := by rw [pow_add, pow_one, pow_mul, hY]
  have fin := joint_filter ((∏ b, s b) ^ (1 + W * A) / ∏ b, s b ^ (γ₀ (.inl b) + 1)) (convolution_shift_identity_witt_vector_measure (convolution_shift_identity_witt_vector_measure (convolution_shift_identity_witt_vector_measure η' (flat_energy r' _ m)) (power_2 A' edge_valuation_dichotomy)) flattening_exists)
    (w' := (1 + W * A) * (w + lam) + 1) (c' := (1 + W * A) * c₀) (by
      zify at hr hA ⊢
      linear_combination (-w : ℤ) * hr - (lam * W : ℤ) * hA) (by rw [hr]; ring)
  rw [gauss_valuation_gauss_valuation_construction_2, pair_five_eq_inv, bounded_isotropic_set_cardinality, jacobian_compatibility_under_map tb f g h, mul_pow, mul_pow, pair_four_eq_neg, ← map_pow (algebraMap K S), mul_pow, mul_pow, mul_pow, large_exponent_constant, degree_formula_local_embedding_approximation, unit_shift_lemma]
  simp only [map_mul, map_pow, map_div₀, map_inv₀] at fin ⊢
  rw [rational_expression_rearrangement hA h_k_witness]
  exact fin

end derivation_approximation_framework.valuation_approximation_main.degree_bound_structure
