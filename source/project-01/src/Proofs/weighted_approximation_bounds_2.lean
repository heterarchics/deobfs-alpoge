import Proofs.transcendence_basis_transfer_3
import Proofs.option_matrix_determinant

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.option_matrix_weighted_approximation
open IntermediateField GT reduction_valuation_roth transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J Submodule Set

section one
variable {Ω R κ Γ ι : Type} [Field Ω] [Field R] [Algebra Ω R] [LinearOrderedCommGroupWithZero Γ]

def wt (v : Valuation R Γ) (S : List Ω) : Γ := (S.map fun a => max 1 (v (algebraMap Ω R a))).prod

theorem wt_cons (v : Valuation R Γ) (c : Ω) (S : List Ω) : wt v (c :: S) = max 1 (v (algebraMap Ω R c)) * wt v S := by
  rw [wt, List.map_cons, List.prod_cons, wt]

theorem wt_append (v : Valuation R Γ) (S S' : List Ω) : wt v (S ++ S') = wt v S * wt v S' := by
  rw [wt, List.map_append, List.prod_append, wt, wt]

theorem wt_ge_one (v : Valuation R Γ) (S : List Ω) : 1 ≤ wt v S := by
  induction S with
  | nil => exact le_rfl
  | cons a S ih => exact (one_le_mul (le_max_left _ _) ih).trans_eq (wt_cons v a S).symm

theorem wt_le_pow (v : Valuation R Γ) (S : List Ω) {H : Γ} (h : 1 ≤ H) (h' : ∀ c ∈ S, v (algebraMap Ω R c) ≤ H) : wt v S ≤ H ^ S.length := by
  induction S with
  | nil => exact (_root_.pow_zero H).ge
  | cons a S ih =>
    rw [wt_cons, List.length_cons, _root_.pow_succ']
    exact mul_le_mul' (max_le h (h' a List.mem_cons_self)) (ih fun c hc => h' c (List.mem_cons_of_mem _ hc))

variable (R) in
theorem wt_uniform_bound_exists {α : Type} [Fintype α] (S : α → List Ω) : ∃ T : List Ω, ∀ a (Γ : Type) [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation R Γ), wt v (S a) ≤ wt v T := by
  have h : ∀ s : Finset α, ∃ T : List Ω, ∀ a ∈ s, ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ),
      wt v (S a) ≤ wt v T := fun s => by
    induction s using Finset.cons_induction with
    | empty => exact ⟨[], fun _ h => (Finset.notMem_empty _ h).elim⟩
    | cons a s _ ih =>
      obtain ⟨T, hT⟩ := ih
      refine ⟨S a ++ T, fun b hb Γ _ v => ?_⟩
      rw [wt_append]
      rcases Finset.mem_cons.1 hb with rfl | hb
      · exact le_mul_of_one_le_right' (wt_ge_one v T)
      · exact (hT b hb Γ v).trans (le_mul_of_one_le_left' (wt_ge_one v _))
  exact (h Finset.univ).imp fun T hT a => hT a (Finset.mem_univ a)

variable [Fintype κ] [DecidableEq κ] (D : κ → Derivation Ω R R)

def galois_representation_structure_sigma_decomposition_and_lattice (v : Valuation R Γ) (m : ℕ) (g : R) (γ : Γ) : Prop := ∃ u : κ → R, (∀ i, v (u i) ≤ 1) ∧ v g ≤ γ * v (wronskian_2x2 D u) ^ m

theorem approximation_from_bounded_function (v : Valuation R Γ) (f : Option κ → R) {μ : Γ} (h : ∀ b, v (f b) ≤ μ) : galois_representation_structure_sigma_decomposition_and_lattice D v 1 (wronskian_divisibility_by_gcd (D ·) f) (μ ^ (Fintype.card κ + 1)) := by
  obtain ⟨b, hb⟩ := Finite.exists_max fun b => v (f b)
  by_cases z : f b = 0
  · refine ⟨0, fun _ => (map_zero v).trans_le zero_le, le_of_eq_of_le ?_ zero_le⟩
    rw [wronskian_divisibility_by_gcd, Matrix.det_eq_zero_of_row_eq_zero none fun j => ?_, map_zero]
    simpa [z] using hb j
  have e : (f ∘ Equiv.swap none b) none = f b := by simp
  have w := determinant_factorization_option_matrix D (f ∘ Equiv.swap none b) (e ▸ z)
  have p := Matrix.det_permute' (Equiv.swap none b) (Matrix.of fun a b : Option κ => a.elim (f b) fun a => D a (f b))
  rw [e] at w
  refine ⟨fun i => (f ∘ Equiv.swap none b) (some i) / f b, fun i => ?_, ?_⟩
  · rw [map_div₀]
    exact div_le_one_of_le₀ (hb _) zero_le
  · have q := congrArg v (p.symm.trans w)
    have s : v (((Equiv.Perm.sign (Equiv.swap none b) : ℤˣ) : ℤ) : R) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap none b)) with s | s <;> simp [s]
    rw [map_mul, map_mul, map_pow, s, one_mul] at q
    rw [_root_.pow_one]
    exact q.trans_le (mul_le_mul' (pow_le_pow_left' (h b) _) le_rfl)

variable {D} {v : Valuation R Γ} {m m' : ℕ} {g g' : R} {γ γ' : Γ}

theorem galois_representation_structure_sigma_decomposition_and_lattice.computable_binary_composition_computable_function_closure_5 (a : galois_representation_structure_sigma_decomposition_and_lattice D v m g γ) (b : galois_representation_structure_sigma_decomposition_and_lattice D v m' g' γ') : ∃ u : κ → R, (∀ i, v (u i) ≤ 1) ∧ v g ≤ γ * v (wronskian_2x2 D u) ^ m ∧
    v g' ≤ γ' * v (wronskian_2x2 D u) ^ m' := by
  obtain ⟨u, p, q⟩ := a
  obtain ⟨u', p', q'⟩ := b
  rcases le_total (v (wronskian_2x2 D u)) (v (wronskian_2x2 D u')) with h | h
  · exact ⟨u', p', q.trans (mul_le_mul' le_rfl (pow_le_pow_left' h _)), q'⟩
  · exact ⟨u, p, q, q'.trans (mul_le_mul' le_rfl (pow_le_pow_left' h _))⟩

theorem galois_representation_structure_sigma_decomposition_and_lattice.smul (a : galois_representation_structure_sigma_decomposition_and_lattice D v m g γ) (l : v g' * γ ≤ γ') : galois_representation_structure_sigma_decomposition_and_lattice D v m (g' * g) γ' :=
  a.imp fun _ h => ⟨h.1, (map_mul v _ _).trans_le ((mul_le_mul' le_rfl h.2).trans ((mul_assoc _ _ _).ge.trans (mul_le_mul' l le_rfl)))⟩

theorem approximation_property_zero_exponent (h : v g ≤ γ) : galois_representation_structure_sigma_decomposition_and_lattice D v 0 g γ := ⟨0, fun _ => (map_zero v).trans_le zero_le, by rwa [_root_.pow_zero, mul_one]⟩

variable (D) in
def height_bound_class (x : ι → R) (m : ℕ) (s : ℤ) : Submodule Ω R where
  carrier := {g | ∃ S : List Ω, ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ) i, (∀ j, v (x j) ≤ v (x i)) →
    v (x i) ≠ 0 → galois_representation_structure_sigma_decomposition_and_lattice D v m g (wt v S * v (x i) ^ s)}
  add_mem' := fun ⟨S, a⟩ ⟨S', b⟩ => ⟨S ++ S', fun Γ _ v i p q => by
    obtain ⟨u, h, h1, h2⟩ := (a Γ v i p q).computable_binary_composition_computable_function_closure_5 (b Γ v i p q)
    rw [wt_append]
    exact ⟨u, h, v.map_add_le (h1.trans (mul_le_mul' (mul_le_mul' (le_mul_of_one_le_right' (wt_ge_one v S')) le_rfl) le_rfl))
      (h2.trans (mul_le_mul' (mul_le_mul' (le_mul_of_one_le_left' (wt_ge_one v S)) le_rfl) le_rfl))⟩⟩
  zero_mem' := ⟨[], fun _ _ v _ _ _ => ⟨0, fun _ => (map_zero v).trans_le zero_le, (map_zero v).trans_le zero_le⟩⟩
  smul_mem' c g := fun ⟨S, a⟩ => ⟨c :: S, fun Γ _ v i p q => by
    rw [Algebra.smul_def]
    refine (a Γ v i p q).smul ?_
    rw [wt_cons, mul_assoc]
    exact mul_le_mul' (le_max_right _ _) le_rfl⟩

variable {x : ι → R} {U U' : Submodule Ω R} {s s' : ℤ}

theorem integral_closure_submodule_mul (a : U ≤ height_bound_class D x m s) (b : U' ≤ height_bound_class D x m' s') : U * U' ≤ height_bound_class D x (m + m') (s + s') := mul_le.2 fun _ p _ q => by
  obtain ⟨S, a⟩ := a p
  obtain ⟨S', b⟩ := b q
  refine ⟨S ++ S', fun Γ _ v i p q => ?_⟩
  obtain ⟨u, h, h1, h2⟩ := (a Γ v i p q).computable_binary_composition_computable_function_closure_5 (b Γ v i p q)
  refine ⟨u, h, ?_⟩
  rw [map_mul, wt_append, zpow_add₀ q, pow_add]
  exact (mul_le_mul' h1 h2).trans_eq (by ac_rfl)

theorem integral_closure_submodule_pow (a : U ≤ height_bound_class D x m s) (n : ℕ) : U ^ n ≤ height_bound_class D x (m * n) (s * n) := by
  induction n with
  | zero =>
    rw [_root_.pow_zero]
    exact one_le.2 ⟨[], fun _ _ v _ _ _ => approximation_property_zero_exponent (by simp [wt])⟩
  | succ n ih =>
    rw [_root_.pow_succ, Nat.cast_succ, mul_add s, mul_one]
    exact integral_closure_submodule_mul ih a

theorem ideal_power_bound_option_matrix_weighted_approximation [Fintype ι] {y : κ → R} {θ : R} {e N a w : ℕ} (ex_mem_degree_sum : noetherian_condition Ω y (D ·) x θ e N) (l : w * (Fintype.card κ + 1) ≤ a) :
    multiplicative_submultiplicative Ω (D ·) x θ a w ≤ height_bound_class D x (e * a + w) 0 := by
  have s : card_product_bound_T Ω x ≤ height_bound_class D x 0 1 := span_le.2 (range_subset_iff.2 fun j => ⟨[], fun _ _ v i p _ => approximation_property_zero_exponent (by simpa [wt] using p j)⟩)
  have W : derivative_span_submodule_derivation_approximation_framework Ω (D ·) x ≤ height_bound_class D x 1 (Fintype.card κ + 1 : ℕ) := span_le.2 (range_subset_iff.2 fun J => ⟨[], fun _ _ v i p _ => by
    rw [zpow_natCast, wt, List.map_nil, List.prod_nil, one_mul]
    exact approximation_from_bounded_function D v (x ∘ J) fun b => p _⟩)
  have t : θ ∈ height_bound_class D x e (-1) := by
    choose S hS using fun i => integral_closure_submodule_mul (integral_closure_submodule_pow W e) (integral_closure_submodule_pow s N) (ex_mem_degree_sum.cert (mul_mem_mul (mem_span_singleton_self θ)
      (pow_mem_pow (card_product_bound_T Ω x) (subset_span (mem_range_self i)) _)))
    obtain ⟨T, hT⟩ := wt_uniform_bound_exists R S
    refine ⟨T, fun Γ _ v i p q => ?_⟩
    have a := (hS i Γ v i p q).smul (g' := (x i ^ (N + e * (Fintype.card κ + 1) + 1))⁻¹) (γ' := wt v T * v (x i) ^ (-1 : ℤ)) (by
      rw [map_inv₀, map_pow, ← zpow_natCast, ← zpow_neg, mul_left_comm, ← zpow_add₀ q]
      refine mul_le_mul' (hT i Γ v) (le_of_eq (congrArg _ ?_))
      push_cast
      ring)
    rwa [mul_comm θ, inv_mul_cancel_left₀ (pow_ne_zero _ (v.ne_zero_iff.1 q)), one_mul, zero_mul, add_zero] at a
  have b := integral_closure_submodule_mul (integral_closure_submodule_mul ((span_singleton_le_iff_mem _ _).2 (integral_closure_submodule_pow le_rfl a (pow_mem_pow _ t a))) (integral_closure_submodule_pow W w))
    (integral_closure_submodule_pow s (a - w * (Fintype.card κ + 1)))
  have c : (-1 * a + (Fintype.card κ + 1 : ℕ) * w + 1 * (a - w * (Fintype.card κ + 1) : ℕ) : ℤ) = 0 := by
    push_cast [Nat.cast_sub l]
    ring
  rwa [c, one_mul, zero_mul, add_zero] at b
end one

theorem transport_object {k Ω R L τ κ I : Type} [Field k] [CharZero k] [Field Ω] [Field R] [Field L] [Algebra k Ω] [Algebra Ω R] [Algebra Ω L]
    [Algebra k L] [IsScalarTower k Ω L] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I]
    {t : τ → Ω} (tb : IsTranscendenceBasis k t) {y : κ → R} {D : κ → Derivation Ω R R} (G_composition : tangent_space_structure y D) (ι : I → R →ₐ[Ω] L)
    {D' : τ ⊕ I × κ → Derivation k L L} (du : ∀ a b, D' a (Z t y ι b) = if a = b then 1 else 0) :
    (∀ p c, D' (.inr p) (algebraMap Ω L c) = 0) ∧ (∀ p i h, D' (.inr p) (ι i h) = if p.1 = i then ι i (D p.2 h) else 0) ∧
    ∀ (s : τ → Ω) (u : I → κ → R), wronskian_2x2 D' (Sum.elim (algebraMap Ω L ∘ s) fun p => ι p.1 (u p.1 p.2)) =
      (Matrix.of fun a b => D' (.inl a) (algebraMap Ω L (s b))).det * ∏ i, ι i (wronskian_2x2 D (u i)) := by
  haveI := tb.isAlgebraic_field
  haveI := mv_poly_zero_coeff k (adjoin k (range t))
  haveI := mv_poly_zero_coeff k Ω
  haveI := G_composition.adjoin_separable
  have z : ∀ p c, D' (.inr p) (algebraMap Ω L c) = 0 := fun p =>
    evaluation_map_zero (Derivation.compAlgebraMap (A := Ω) (D' (.inr p))) (range t) (by
      rintro _ ⟨b, rfl⟩
      exact (du (.inr p) (.inl b)).trans (by simp))
  have e : ∀ p i h, D' (.inr p) (ι i h) = if p.1 = i then ι i (D p.2 h) else 0 := fun p i h => by
    let θ : Derivation Ω L L := .mk' ⟨⟨D' (.inr p), map_add _⟩, fun c a => by simp [Algebra.smul_def, z]⟩ (D' (.inr p)).leibniz
    have e : ∀ b, θ (ι i (y b)) = if p = (i, b) then 1 else 0 := fun b => (du (.inr p) (.inr (i, b))).trans (by simp)
    refine (parametrized_family_existence G_composition.dual (ι i) θ h).trans ?_
    simp only [e]
    obtain ⟨i', a⟩ := p
    by_cases h : i' = i <;> simp [h]
  refine ⟨z, e, fun s u => Eq.trans (congrArg Matrix.det ?_) ((Matrix.det_fromBlocks_zero₂₁
    (Matrix.of fun a b => D' (.inl a) (algebraMap Ω L (s b))) (Matrix.of fun a p => D' (.inl a) (ι p.1 (u p.1 p.2)))
    ((Matrix.blockDiagonal fun i => (ι i).mapMatrix (Matrix.of fun a b => D a (u i b))).submatrix (Equiv.prodComm I κ)
      (Equiv.prodComm I κ))).trans ?_)⟩
  · ext (a | ⟨i, a⟩) (b | ⟨j, b⟩)
    · rfl
    · rfl
    · exact z _ _
    · refine (e (i, a) j _).trans ?_
      by_cases h : i = j <;> simp [h, Matrix.blockDiagonal_apply]
  · rw [Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => (AlgHom.map_det _ _).symm)

theorem init : derivation_approximation_framework.factorization_with_degree_bound := by
  intro k _ _ Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D _ tb G_composition _ _ M x θ e N ex_mem_degree_sum a w l U hU
  obtain ⟨n, g, hg⟩ := fg_iff_exists_fin_generating_family.1 ((fg_of_derivation_expression _ x θ a w).of_le hU)
  choose S hS using fun j => ideal_power_bound_option_matrix_weighted_approximation ex_mem_degree_sum l (hU (hg.le (subset_span (mem_range_self j))))
  obtain ⟨T, hT⟩ := wt_uniform_bound_exists R S
  generalize e * a + w = m at hS ⊢
  have tm : ∀ j, t j ∈ T ++ Finset.univ.toList.map t := fun j => by simp
  refine ⟨_, (T ++ Finset.univ.toList.map t).get, n, g, hg, range_subset_iff.2 fun j => List.mem_iff_get.1 (tm j),
    fun I _ _ => ⟨T.length * Fintype.card I + 2 * Fintype.card τ * m, fun L _ _ _ _ ι _ J D' h_tangent_struct O _ => ?_⟩⟩
  have hb : ∀ c ∈ T ++ Finset.univ.toList.map t, O.valuation (algebraMap Ω L c) ≤
      ht (algebraMap Ω L ∘ (T ++ Finset.univ.toList.map t).get) O := fun c hc => by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hc
    exact valuation_le_height (algebraMap Ω L ∘ (T ++ Finset.univ.toList.map t).get) O i
  have H1 := height_one_le_derivation_approximation_framework (algebraMap Ω L ∘ (T ++ Finset.univ.toList.map t).get) O
  show tale_point_data D' O m _ (ht (algebraMap Ω L ∘ (T ++ Finset.univ.toList.map t).get) O ^ _)
  generalize ht (algebraMap Ω L ∘ (T ++ Finset.univ.toList.map t).get) O = H at hb H1 ⊢
  have f : ∀ i, ∃ u : κ → R, (∀ b, ι i (u b) ∈ O) ∧
      O.valuation (ι i (g (J i))) ≤ H ^ T.length * O.valuation (ι i (wronskian_2x2 D u)) ^ m := fun i => by
    let v := O.valuation.comap (ι i : R →+* L)
    obtain ⟨i₁, h₁⟩ := ex_mem_degree_sum.mem (mem_insert _ _)
    haveI : Nonempty (Fin M) := ⟨i₁⟩
    obtain ⟨j, hj⟩ := Finite.exists_max fun j => v (x j)
    obtain ⟨u, p, q⟩ := hS (J i) _ v j hj (zero_lt_one.trans_le ((map_one v).ge.trans ((congrArg v h₁).ge.trans (hj i₁)))).ne'
    refine ⟨u, fun b => (O.valuation_le_one_iff _).1 (p b), q.trans (mul_le_mul' ?_ le_rfl)⟩
    rw [zpow_zero, mul_one]
    exact (hT _ _ v).trans (wt_le_pow v T H1 fun c hc =>
      (congrArg O.valuation ((ι i).commutes c)).trans_le (hb c (List.mem_append_left _ hc)))
  choose u hu hu' using f
  have f : ∀ b, ∃ (s : Ω) (d : L), algebraMap Ω L s ∈ O ∧ 1 ≤ H ^ 2 * O.valuation d ∧
      ∀ a, D' (.inl a) (algebraMap Ω L s) = if a = b then d else 0 := fun b => by
    have du : ∀ a, D' (.inl a) (algebraMap Ω L (t b)) = if a = b then 1 else 0 := fun a =>
      (h_tangent_struct.dual (.inl a) (.inl b)).trans (by simp)
    by_cases h : algebraMap Ω L (t b) ∈ O
    · exact ⟨t b, 1, h, by rw [map_one, mul_one]; exact one_le_pow_of_one_le' H1 _, du⟩
    · have z : algebraMap Ω L (t b) ≠ 0 := fun z => h (z ▸ O.zero_mem)
      refine ⟨(t b)⁻¹, -(algebraMap Ω L (t b))⁻¹ ^ 2, by rw [map_inv₀]; exact (O.mem_or_inv_mem _).resolve_left h, ?_, fun a => ?_⟩
      · rw [Valuation.map_neg, map_pow, map_inv₀, ← mul_pow]
        exact one_le_pow_of_one_le' ((le_mul_inv_iff₀ (O.valuation.pos_iff.2 z)).2 ((one_mul _).trans_le (hb _ (tm b)))) _
      · rw [map_inv₀, Derivation.leibniz_inv, du]
        split_ifs <;> simp
  choose s d hs h1 hd using f
  refine ⟨Sum.elim (algebraMap Ω L ∘ s) fun p => ι p.1 (u p.1 p.2), ?_, ?_⟩
  · rintro (b | p)
    exacts [hs b, hu _ _]
  have dg : (Matrix.of fun a b => D' (.inl a) (algebraMap Ω L (s b))) = Matrix.diagonal d := by
    ext a b
    rw [Matrix.of_apply, hd, Matrix.diagonal_apply]
    split_ifs with h
    exacts [congrArg d h.symm, rfl]
  rw [(transport_object tb G_composition ι h_tangent_struct.dual).2.2, dg, Matrix.det_diagonal, map_mul, map_prod, map_prod, map_prod]
  have a1 := Finset.prod_le_prod' (s := Finset.univ) fun i _ => hu' i
  have a2 := one_le_pow_of_one_le' (Finset.one_le_prod' (s := Finset.univ) fun b _ => h1 b) m
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul] at a1 a2
  rw [Finset.prod_pow] at a1
  refine a1.trans ((le_mul_of_one_le_right' a2).trans_eq ?_)
  rw [mul_pow, mul_pow, pow_add, ← pow_mul]
  ac_rfl

end derivation_approximation_framework.option_matrix_weighted_approximation
