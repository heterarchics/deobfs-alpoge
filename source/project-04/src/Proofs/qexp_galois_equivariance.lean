module
public import Proofs.weierstrass_eisenstein_invariants
public import Proofs.q_expansion_properties

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

section section_name_29

variable {p : ℕ}

private theorem qexp_series_negation {A : ℕ} {F : ℍ → ℂ} {φ : ℕ → ℂ}
    (h : qexp_weakly_holomorphic p A F φ) : qexp_weakly_holomorphic p A (-F) (-φ) := by
  refine ⟨h.1.neg, fun τ => ?_⟩
  simpa [neg_mul, mul_neg] using (h.2 τ).neg

private theorem qexp_series_constant (r : ℂ) (φ : ℕ → ℂ) (h0 : φ 0 = r)
    (h : ∀ n, n ≠ 0 → φ n = 0) : qexp_weakly_holomorphic p 0 (fun _ => r) φ := by
  refine ⟨mdifferentiable_const, fun τ => ?_⟩
  have := hasSum_single (f := fun n => φ n * Function.Periodic.qParam p τ ^ n) 0
    (fun b hb => by simp [h b hb])
  simpa [h0] using this

private theorem qexp_series_uniqueness {A : ℕ} {F F' : ℍ → ℂ} {φ : ℕ → ℂ}
    (h : qexp_weakly_holomorphic p A F φ) (h' : qexp_weakly_holomorphic p A F' φ) : F = F' := by
  funext τ
  exact mul_left_cancel₀ (pow_ne_zero _ (Function.Periodic.qParam_ne_zero _))
    ((h.2 τ).unique (h'.2 τ))

variable [Fact p.Prime]

private theorem qexp_series_shift {A : ℕ} {F : ℍ → ℂ} {c : ℕ → cyclotomic_subring p}
    (h : qexp_weakly_holomorphic p A F fun k => (c k : ℂ)) (B : ℕ) :
    qexp_weakly_holomorphic p (A + B) F
      fun k => ((if B ≤ k then c (k - B) else 0 : cyclotomic_subring p) : ℂ) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have e : (fun k => ((if B ≤ k then c (k - B) else 0 : cyclotomic_subring p) : ℂ)) =
      fun n => if B ≤ n then (c (n - B) : ℂ) else 0 := by
    funext k
    split_ifs <;> simp
  rw [e]
  exact h.shift B

variable (σ : cyclotomic_subring p ≃+* cyclotomic_subring p)

private theorem qexp_series_shift_with_galois {A : ℕ} {F : ℍ → ℂ} {c : ℕ → cyclotomic_subring p}
    (h : qexp_weakly_holomorphic p A F fun k => (σ (c k) : ℂ)) (B : ℕ) :
    qexp_weakly_holomorphic p (A + B) F fun k => (σ (if B ≤ k then c (k - B) else 0) : ℂ) := by
  have e : (fun k => (σ (if B ≤ k then c (k - B) else 0) : ℂ)) =
      fun k => ((if B ≤ k then σ (c (k - B)) else 0 : cyclotomic_subring p) : ℂ) := by
    funext k
    split_ifs <;> simp
  rw [e]
  exact qexp_series_shift (c := fun k => σ (c k)) h B

private def galois_equivariant_qexp_pairs : Set ((ℍ → ℂ) × (ℍ → ℂ)) :=
  {x | ∃ (A : ℕ) (c : ℕ → cyclotomic_subring p), qexp_weakly_holomorphic p A x.1 (fun k => (c k : ℂ)) ∧
    qexp_weakly_holomorphic p A x.2 fun k => (σ (c k) : ℂ)}

private theorem shift_qexp_coefficients {A : ℕ} {x : (ℍ → ℂ) × (ℍ → ℂ)} {c : ℕ → cyclotomic_subring p}
    (h₁ : qexp_weakly_holomorphic p A x.1 fun k => (c k : ℂ))
    (h₂ : qexp_weakly_holomorphic p A x.2 fun k => (σ (c k) : ℂ)) (B : ℕ) :
    ∃ c' : ℕ → cyclotomic_subring p, qexp_weakly_holomorphic p (A + B) x.1 (fun k => (c' k : ℂ)) ∧
      qexp_weakly_holomorphic p (A + B) x.2 fun k => (σ (c' k) : ℂ) :=
  ⟨_, qexp_series_shift h₁ B, qexp_series_shift_with_galois σ h₂ B⟩

private theorem constant_pair_in_set (r : cyclotomic_subring p) :
    ((fun _ => (r : ℂ)), (fun _ => (σ r : ℂ))) ∈ galois_equivariant_qexp_pairs σ := by
  refine ⟨0, fun n => if n = 0 then r else 0, ?_, ?_⟩
  · exact qexp_series_constant _ _ (by simp) (fun n hn => by simp [hn])
  · exact qexp_series_constant _ _ (by simp) (fun n hn => by simp [hn])

private def modular_pair_subring : Subring ((ℍ → ℂ) × (ℍ → ℂ)) where
  carrier := galois_equivariant_qexp_pairs σ
  mul_mem' := by
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    rintro x y ⟨A, c, hx₁, hx₂⟩ ⟨B, d, hy₁, hy₂⟩
    refine ⟨A + B, fun n => ∑ i ∈ Finset.range (n + 1), c i * d (n - i), ?_, ?_⟩
    · convert hx₁.mul hy₁ using 1
      funext n
      simp
    · convert hx₂.mul hy₂ using 1
      funext n
      simp
  one_mem' := by
    have := constant_pair_in_set σ 1
    simp only [map_one, OneMemClass.coe_one] at this
    exact this
  add_mem' := by
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    rintro x y ⟨A, c, hx₁, hx₂⟩ ⟨B, d, hy₁, hy₂⟩
    obtain ⟨c', hc₁, hc₂⟩ := shift_qexp_coefficients σ hx₁ hx₂ B
    obtain ⟨d', hd₁, hd₂⟩ := shift_qexp_coefficients σ hy₁ hy₂ A
    rw [Nat.add_comm B A] at hd₁ hd₂
    refine ⟨A + B, c' + d', ?_, ?_⟩
    · convert hc₁.add hd₁ using 1
    · convert hc₂.add hd₂ using 1
      funext n
      simp
  zero_mem' := by
    have := constant_pair_in_set σ 0
    simp only [map_zero, ZeroMemClass.coe_zero] at this
    exact this
  neg_mem' := by
    rintro x ⟨A, c, hx₁, hx₂⟩
    refine ⟨A, -c, ?_, ?_⟩
    · convert qexp_series_negation hx₁ using 1
    · convert qexp_series_negation hx₂ using 1
      funext n
      simp

private theorem second_component_determined_j_invariant_torsion {x y : (ℍ → ℂ) × (ℍ → ℂ)} (hx : x ∈ galois_equivariant_qexp_pairs σ)
    (hy : y ∈ galois_equivariant_qexp_pairs σ) (h : x.1 = y.1) : x.2 = y.2 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨A, c, hx₁, hx₂⟩ := hx
  obtain ⟨B, d, hy₁, hy₂⟩ := hy
  obtain ⟨c', hc₁, hc₂⟩ := shift_qexp_coefficients σ hx₁ hx₂ B
  obtain ⟨d', hd₁, hd₂⟩ := shift_qexp_coefficients σ hy₁ hy₂ A
  rw [Nat.add_comm B A] at hd₁ hd₂
  rw [h] at hc₁
  have e := hc₁.unique_2 hd₁
  have e' : c' = d' := funext fun k => Subtype.ext (by simpa using congrFun e k)
  subst e'
  exact qexp_series_uniqueness hc₂ hd₂

end section_name_29

private theorem permute_polynomial_product_under_ring_equiv (scaled_lambda_bound_2 : integrality_condition_valuation_height_bounds_5) {p : ℕ} [Fact p.Prime]
    {ι : Type} [Fintype ι] (f : ι → ℍ → ℂ) (β : ι → ℕ → cyclotomic_subring p) (M : ℕ)
    (hf : ∀ a, qexp_weakly_holomorphic p M (f a) fun k => (β a k : ℂ))
    (σ : cyclotomic_subring p ≃+* cyclotomic_subring p) (l : ι ≃ ι) (hl : ∀ a k, σ (β a k) = β (l a) k)
    (S : Finset (Equiv.Perm ι)) (H : MvPolynomial (Option ι) (Polynomial (cyclotomic_subring p)))
    (hH : ∀ τ : ℍ, ∏ e ∈ S, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) *
        MvPolynomial.C (f (e a) τ)) =
      MvPolynomial.map (Polynomial.eval₂RingHom (cyclotomic_subring p).subtype (modular_j_invariant_ratio τ)) H)
    (τ : ℍ) :
    ∏ e ∈ S, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) *
        MvPolynomial.C (f (l (e a)) τ)) =
      MvPolynomial.map (Polynomial.eval₂RingHom (cyclotomic_subring p).subtype (modular_j_invariant_ratio τ))
        (MvPolynomial.map
          (Polynomial.mapRingHom (σ : cyclotomic_subring p →+* cyclotomic_subring p)) H) := by
  let G := modular_pair_subring σ
  let F : ι → G := fun b => ⟨(f b, f (l b)), M, β b, hf b, by simpa only [hl] using hf (l b)⟩
  let Q : MvPolynomial (Option ι) G :=
    ∏ e ∈ S, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (F (e a)))
  let ψ₁ : ℍ → G →+* ℂ := fun t => ((Pi.evalRingHom (fun _ : ℍ => ℂ) t).comp
    (RingHom.fst (ℍ → ℂ) (ℍ → ℂ))).comp G.subtype
  let ψ₂ : ℍ → G →+* ℂ := fun t => ((Pi.evalRingHom (fun _ : ℍ => ℂ) t).comp
    (RingHom.snd (ℍ → ℂ) (ℍ → ℂ))).comp G.subtype
  have h₁ : ∀ t, MvPolynomial.map (ψ₁ t) Q = ∏ e ∈ S, (MvPolynomial.X none - ∑ a,
      MvPolynomial.X (some a) * MvPolynomial.C (f (e a) t)) := by
    intro t
    simp [Q, map_prod, MvPolynomial.map_X, MvPolynomial.map_C, ψ₁, F]
  have h₂ : MvPolynomial.map (ψ₂ τ) Q = ∏ e ∈ S, (MvPolynomial.X none - ∑ a,
      MvPolynomial.X (some a) * MvPolynomial.C (f (l (e a)) τ)) := by
    simp [Q, map_prod, MvPolynomial.map_X, MvPolynomial.map_C, ψ₂, F]
  rw [← h₂]
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  have hx : (Q.coeff m : (ℍ → ℂ) × (ℍ → ℂ)).1 =
      fun t => Polynomial.aeval (modular_j_invariant_ratio t) (H.coeff m) := by
    funext t
    have := congrArg (fun P : MvPolynomial (Option ι) ℂ => P.coeff m) ((h₁ t).trans (hH t))
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map] at this
    exact this
  obtain ⟨A, c, hc₁, hc₂⟩ := (Q.coeff m).2
  rw [hx] at hc₁
  have hy : ((fun t => Polynomial.aeval (modular_j_invariant_ratio t) (H.coeff m)),
      fun t => Polynomial.aeval (modular_j_invariant_ratio t) ((H.coeff m).map
        (σ : cyclotomic_subring p →+* cyclotomic_subring p))) ∈ galois_equivariant_qexp_pairs σ :=
    ⟨A, c, hc₁, galois_equiv_preserves_convergence scaled_lambda_bound_2 _ A c hc₁ σ⟩
  have := second_component_determined_j_invariant_torsion σ (Q.coeff m).2 hy hx
  exact congrFun this τ

private theorem existence_of_permutation_matching_under_embedding (scaled_lambda_bound_2 : integrality_condition_valuation_height_bounds_5) {p : ℕ} [Fact p.Prime]
    {ι : Type} [Fintype ι] (f : ι → ℍ → ℂ) (β : ι → ℕ → cyclotomic_subring p) (M : ℕ)
    (hf : ∀ a, qexp_weakly_holomorphic p M (f a) fun k => (β a k : ℂ))
    (σ : cyclotomic_subring p ≃+* cyclotomic_subring p) (l : ι ≃ ι) (hl : ∀ a k, σ (β a k) = β (l a) k)
    (E : Subfield ℂ) (hE : ∀ x ∈ cyclotomic_subring p, x ∈ E) (s : E →+* ℂ)
    (hs : ∀ x (hx : x ∈ cyclotomic_subring p), s ⟨x, hE x hx⟩ = σ ⟨x, hx⟩)
    (τ₀ τ' : ℍ) (fatou_component : ∀ a, f a τ₀ ∈ E) (hj : modular_j_invariant_ratio τ₀ ∈ E)
    (hj' : modular_j_invariant_ratio τ' = s ⟨modular_j_invariant_ratio τ₀, hj⟩)
    (S : Finset (Equiv.Perm ι)) (hS : 1 ∈ S)
    (H : MvPolynomial (Option ι) (Polynomial (cyclotomic_subring p)))
    (hH : ∀ τ : ℍ, ∏ e ∈ S, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) *
        MvPolynomial.C (f (e a) τ)) =
      MvPolynomial.map (Polynomial.eval₂RingHom (cyclotomic_subring p).subtype (modular_j_invariant_ratio τ)) H) :
    ∃ e ∈ S, ∀ a, s ⟨f (e a) τ₀, fatou_component _⟩ = f (l a) τ' := by
  classical
  have hrel := permute_polynomial_product_under_ring_equiv scaled_lambda_bound_2 f β M hf σ l hl S H hH τ'
  let incl : cyclotomic_subring p →+* E :=
    (cyclotomic_subring p).subtype.codRestrict E fun x => hE x x.2
  let ε : Polynomial (cyclotomic_subring p) →+* E := Polynomial.eval₂RingHom incl ⟨modular_j_invariant_ratio τ₀, hj⟩
  have hε : E.subtype.comp ε = Polynomial.eval₂RingHom (cyclotomic_subring p).subtype (modular_j_invariant_ratio τ₀) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [ε, incl]
      rfl
    · simp [ε]
  have h_second_component_4 : s.comp ε = (Polynomial.eval₂RingHom (cyclotomic_subring p).subtype (modular_j_invariant_ratio τ')).comp
      (Polynomial.mapRingHom (σ : cyclotomic_subring p →+* cyclotomic_subring p)) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coe_eval₂RingHom,
        Polynomial.coe_mapRingHom, Polynomial.map_C, RingHom.coe_coe, Polynomial.eval₂_C,
        Subring.subtype_apply]
      change s (Polynomial.eval₂ incl _ (Polynomial.C r)) = _
      rw [Polynomial.eval₂_C]
      exact hs r r.2
    · simpa [ε] using hj'.symm
  let bounded_growth_conditions : MvPolynomial (Option ι) E := ∏ e ∈ S, (MvPolynomial.X none - ∑ a,
    MvPolynomial.X (some a) * MvPolynomial.C (⟨f (e a) τ₀, fatou_component _⟩ : E))
  have h_one_le_prod : bounded_growth_conditions = MvPolynomial.map ε H := by
    apply MvPolynomial.map_injective E.subtype Subtype.val_injective
    rw [MvPolynomial.map_map, hε, ← hH τ₀]
    simp [bounded_growth_conditions, map_prod, MvPolynomial.map_X, MvPolynomial.map_C]
  have log_bound : ∏ e ∈ S, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) *
      MvPolynomial.C (s ⟨f (e a) τ₀, fatou_component _⟩)) = ∏ e ∈ S, (MvPolynomial.X none - ∑ a,
      MvPolynomial.X (some a) * MvPolynomial.C (f (l (e a)) τ')) := by
    rw [hrel, MvPolynomial.map_map, ← h_second_component_4, ← MvPolynomial.map_map, ← h_one_le_prod]
    simp [bounded_growth_conditions, map_prod, MvPolynomial.map_X, MvPolynomial.map_C]
  let w : Option ι → MvPolynomial ι ℂ := fun o =>
    o.elim (∑ a, MvPolynomial.X a * MvPolynomial.C (f (l a) τ')) MvPolynomial.X
  have hz := congrArg (MvPolynomial.aeval w) log_bound
  have hR : MvPolynomial.aeval w (∏ e ∈ S, (MvPolynomial.X none - ∑ a,
      MvPolynomial.X (some a) * MvPolynomial.C (f (l (e a)) τ'))) = 0 := by
    rw [map_prod]
    refine Finset.prod_eq_zero hS ?_
    simp [w]
  rw [hR, map_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨e, he, h_pos_im⟩ := hz
  refine ⟨e, he, fun a => ?_⟩
  have : f (l a) τ' - s ⟨f (e a) τ₀, fatou_component _⟩ = 0 := by
    simpa [w] using congrArg (MvPolynomial.eval fun b => if b = a then (1 : ℂ) else 0) h_pos_im
  exact (sub_eq_zero.1 this).symm

theorem sl2z_action_realizes_galois_permutation (h_intro_var_19 : symmetric_function_factorization_valuation_height_bounds_5) (scaled_lambda_bound_2 : integrality_condition_valuation_height_bounds_5) {p : ℕ} [Fact p.Prime]
    {ι : Type} [Finite ι] [MulAction SL(2, ℤ) ι] (f : ι → ℍ → ℂ) (β : ι → ℕ → cyclotomic_subring p)
    (M : ℕ) (hf : ∀ a, qexp_weakly_holomorphic p M (f a) fun k => (β a k : ℂ))
    (hinv : ∀ (g : SL(2, ℤ)) a τ, f (g • a) (g • τ) = f a τ)
    (σ : cyclotomic_subring p ≃+* cyclotomic_subring p) (l : ι ≃ ι) (hl : ∀ a k, σ (β a k) = β (l a) k)
    (E : Subfield ℂ) (hE : ∀ x ∈ cyclotomic_subring p, x ∈ E) (s : E →+* ℂ)
    (hs : ∀ x (hx : x ∈ cyclotomic_subring p), s ⟨x, hE x hx⟩ = σ ⟨x, hx⟩)
    (τ₀ τ' : ℍ) (fatou_component : ∀ a, f a τ₀ ∈ E) (hj : modular_j_invariant_ratio τ₀ ∈ E)
    (hj' : modular_j_invariant_ratio τ' = s ⟨modular_j_invariant_ratio τ₀, hj⟩) :
    ∃ g : SL(2, ℤ), ∀ a, s ⟨f (g • a) τ₀, fatou_component _⟩ = f (l a) τ' := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨H, hH⟩ := h_intro_var_19 (cyclotomic_subring p) ι p M f (Fact.out : p.Prime).pos
    (fun a => ⟨fun k => (β a k : ℂ), fun k => (β a k).2, hf a⟩) hinv
  obtain ⟨e, he, h_remainder_6⟩ := existence_of_permutation_matching_under_embedding scaled_lambda_bound_2 f β M hf σ l hl E hE s hs τ₀ τ' fatou_component hj hj' _
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, fun a => by simp⟩) H hH
  obtain ⟨g, hg⟩ := (Finset.mem_filter.1 he).2
  refine ⟨g, fun a => ?_⟩
  rw [← h_remainder_6 a, hg a]

end valuation_height_bounds_4
