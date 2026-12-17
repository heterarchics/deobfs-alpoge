import Proofs.derivation_valuation_bound_2
import Proofs.ring_hom_equivalence
import Proofs.transcendence_span_submodule
import Proofs.transcendence_basis_transfer_2
set_option autoImplicit false

namespace transcendence_main_conjectures.valuation_ideal_approx.C
open IntermediateField Set Submodule derivation_approximation_framework transcendence_bounded_freeness.dual_pair_separation.J
open derivation_approximation_framework.dvr_transcendence_basis_embedding.field_lifting_and_implicit_function (reduction_structure_residue_map_module_structure)
open Fintype (card)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
section
variable {F R ι τ : Type} [Field F] [Field R] [Algebra F R] [Fintype ι] [Fintype τ] {V : Submodule F R}
theorem power_2 (o : 1 ∈ V) {a b : ℕ} (l : a ≤ b) : V ^ a ≤ V ^ b := pow_le_pow_right' (one_le.2 o) l
theorem rel_mul_pow_lift (o : 1 ∈ V) {y : ι → R} (h : ∀ i, y i ∈ V) {p : ℕ} (α : ι → Fin p) : ∏ i, y i ^ (α i).1 ∈ V ^ (card ι * p) := by
  classical
  have : ∀ s : Finset ι, ∏ i ∈ s, y i ^ (α i).1 ∈ V ^ (s.card * p) := fun s => s.induction_on (by simp) fun a s n q => by
    rw [Finset.prod_insert n, Finset.card_insert_of_notMem n, add_mul, one_mul, add_comm, pow_add]
    exact mul_mem_mul (power_2 o (α a).2.le (pow_mem_pow _ (h a) _)) q
  exact this _
theorem eval_shift_hom [DecidableEq ι] [DecidableEq τ] {p s j : ℕ} (C : R →+ R) (Z : ι ⊕ τ → R) (gen : ∀ g, ∃ h : (ι ⊕ τ → Fin p) → R, g = ∑ α, h α ^ p * ∏ i, Z i ^ (α i).1)
    (lin : ∀ a b, C (a ^ p * b) = a * C b) {b : R} (one : C b = 1) {B Q G H : Submodule F R} (box_power : 1 ∈ B) (box_scalar_multiple : ∀ i, Z (.inl i) ∈ B) (v1 : 1 ∈ V) (v2 : ∀ i, Z (.inr i) ∈ V)
    {q η : R} (q0 : q ≠ 0) (eta_pos : η ≠ 0) (map_int_poly_to_rat : q ∈ Q) (h_eta_in_o : η ∈ H) (le : Q * (B ^ (card ι * (2 * s)) * V ^ ((card τ + 2) * s)) ≤ G) (e : p = s * j + (s + 1)) (l : (card τ + 2) * (s + 1) ≤ p)
    {N : Set R} (h : ∀ g ∈ G ^ j * H, C g ∈ N) : ∃ c ≠ 0, c ∈ N ∧ ∀ i, Z (.inr i) * c ∈ N := by
  have y_is_nonzero : q ^ j * η ≠ 0 := mul_ne_zero (pow_ne_zero _ q0) eta_pos
  obtain ⟨α, n⟩ : ∃ α : ι ⊕ τ → Fin p, C (q ^ j * η * ∏ i, Z i ^ (α i).1) ≠ 0 := by
    by_contra! z
    obtain ⟨c, k⟩ := gen (b / (q ^ j * η))
    rw [← mul_div_cancel₀ b y_is_nonzero, k, Finset.mul_sum, map_sum, Finset.sum_eq_zero fun α _ => by rw [mul_left_comm, lin, z, mul_zero]] at one
    exact zero_ne_one one
  have k : ∀ x ∈ V, x * C (q ^ j * η * ∏ i, Z i ^ (α i).1) ∈ N := fun x m => by
    rw [← lin, Fintype.prod_sum_type, show ∀ a b c d e : R, a * (b * c * (d * e)) = b * (d * (e * a)) * c from fun _ _ _ _ _ => by ring]
    refine h _ (mul_mem_mul (pow_le_pow_left' le j ?_) h_eta_in_o)
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    refine mul_mem_mul (pow_mem_pow _ map_int_poly_to_rat _) (mul_mem_mul (power_2 box_power ?_ (rel_mul_pow_lift box_power box_scalar_multiple fun i => α (.inl i))) (power_2 v1 (a := card τ * p + p) ?_ ?_))
    · rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (by nlinarith)
    · nlinarith
    · rw [pow_add]
      exact mul_mem_mul (rel_mul_pow_lift v1 v2 fun i => α (.inr i)) (pow_mem_pow _ m _)
  exact ⟨_, n, one_mul (C _) ▸ k 1 v1, fun i => k _ (v2 i)⟩
theorem sub_2 (f : V.FG) (T : Finset R) : ∃ U : Submodule F R, U.FG ∧ ∀ h, h ∈ U ↔ h ∈ V ∧ ∀ y ∈ T, y * h ∈ V :=
  ⟨V ⊓ ⨅ y ∈ T, V.comap (LinearMap.mulLeft F y), f.of_le inf_le_left, fun h => by simp⟩
theorem alg_closed_preservation (V : Submodule F R) : ∃ P : R →ₗ[F] R, ∀ x, P x = 0 ↔ x ∈ V := by
  obtain ⟨g, e⟩ := V.mkQ.exists_rightInverse_of_surjective V.range_mkQ
  exact ⟨g ∘ₗ V.mkQ, fun x => (map_eq_zero_iff g (Function.LeftInverse.injective (g := V.mkQ) (DFunLike.congr_fun e))).trans (Submodule.Quotient.mk_eq_zero V)⟩
theorem power_le_restrict_scalars {k : Type} [Field k] [Algebra F k] [Algebra k R] [IsScalarTower F k R] {U : Submodule k R} (h : V ≤ U.restrictScalars F) (n : ℕ) : V ^ n ≤ (U ^ n).restrictScalars F := by
  induction n with
  | zero => exact (pow_zero V).trans_le (Submodule.one_le.2 (show 1 ∈ U ^ 0 from Submodule.one_le.1 (pow_zero U).ge))
  | succ n q =>
    rw [pow_succ, pow_succ]
    exact mul_le.2 fun _ a _ b => mul_mem_mul (M := U ^ n) (N := U) (q a) (h b)
end
theorem nat_sub_ceil_div_one {μ : ℕ} (h : 0 < μ) (x : ℕ) : x + 1 - (x + 1) ⌈/⌉ μ = x - x / μ := by
  rw [Nat.ceilDiv_eq_add_pred_div, show x + 1 + μ - 1 = x + μ by omega, Nat.add_div_right _ h, Nat.add_sub_add_right]
theorem nat_mul_floor_div_inequality {μ : ℕ} (h : 0 < μ) (r A : ℕ) : r * A - r * A / μ ≤ r * (A - A / μ) := by
  rw [Nat.mul_sub]
  exact Nat.sub_le_sub_left ((Nat.le_div_iff_mul_le h).2 (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))) _
theorem nat_mul_ceil_div_inequality {μ : ℕ} (h : 0 < μ) (r A : ℕ) : r * A - (r * A) ⌈/⌉ μ ≤ r * (A - A / μ) :=
  (Nat.sub_le_sub_left (by rw [Nat.ceilDiv_eq_add_pred_div]; exact Nat.div_le_div_right (by omega)) _).trans (nat_mul_floor_div_inequality h r A)
def box_eqv (ι : Type) {σ τ : Type} {i : σ} (ε : {j // j ≠ i} ≃ τ) : {j : ι ⊕ σ // j ≠ .inr i} ≃ ι ⊕ τ where
  toFun
    | ⟨.inl a, _⟩ => .inl a
    | ⟨.inr b, h⟩ => .inr (ε ⟨b, fun e => h (congrArg _ e)⟩)
  invFun := Sum.elim (fun a => ⟨.inl a, Sum.inl_ne_inr⟩) fun b => ⟨.inr (ε.symm b).1, fun h => (ε.symm b).2 (Sum.inr_injective h)⟩
  left_inv := by rintro ⟨a | b, h⟩ <;> simp
  right_inv := by rintro (a | b) <;> simp

variable {k L S σ τ : Type} [Field k] [Field L] [Field S] [Algebra k L] [Algebra k S] [Fintype σ] [DecidableEq σ] {O : ValuationSubring L} {φ : O →+* S}
omit [Fintype σ] [DecidableEq σ] in
theorem transcendence_basis_valuation_lt_one [IsLocalHom φ] (cs : ∀ c : k, reduction_structure_residue_map_module_structure φ (algebraMap k L c) (algebraMap k S c)) {Z : σ → L} {i : σ} (tb : IsTranscendenceBasis k Z) (v : O.valuation (Z i) < 1)
    {w : {j // j ≠ i} → S} (hw : ∀ j, reduction_structure_residue_map_module_structure φ (Z j.1) (w j)) (independent_2 : AlgebraicIndependent k w) : transcendence_basis_special_element k O Z i := by
  refine ⟨tb, v, fun P P0 n => ?_⟩
  obtain ⟨Q, rfl⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range P (Subtype.val : {j // j ≠ i} → σ) Subtype.val_injective fun j m => ⟨⟨j, fun e => n (e ▸ m)⟩, rfl⟩
  have r : ∀ Q : MvPolynomial {j // j ≠ i} k, reduction_structure_residue_map_module_structure φ (MvPolynomial.aeval (Z ∘ Subtype.val) Q) (MvPolynomial.aeval w Q) := fun Q => by
    induction Q using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]; exact cs c
    | add _ _ a b => rw [map_add, map_add]; exact a.add b
    | mul_X _ j a => rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]; exact a.mul (hw j)
  rw [MvPolynomial.aeval_rename]
  exact (r Q).val fun z => P0 (by rw [algebraicIndependent_iff.1 independent_2 Q z, map_zero])
theorem conditional_vector_value {E : σ → Derivation k L L} {U : ValuationSubring L} {π ϖ g : L} {n d r e A : ℕ} (un : uniform_random_variable U ϖ) (h : cone_small_valuation E U n (g * ϖ ^ d) 1) (l : d ≤ r * e) :
    cone_small_valuation E U n (π ^ (r * A) * g) (U.valuation (π ^ A / ϖ ^ e) ^ r) := by
  obtain ⟨f, q⟩ := Nat.exists_eq_add_of_le l
  have := un.1
  rw [show π ^ (r * A) * g = (π ^ A / ϖ ^ e) ^ r * ϖ ^ f * (g * ϖ ^ d) by
    rw [div_pow, ← pow_mul' ϖ, q, pow_add, ← pow_mul']
    field_simp]
  refine h.smul ?_
  rw [mul_one, map_mul, map_pow, map_pow]
  exact mul_le_of_le_one_right' (pow_le_one' un.2.1.le _)
def bounded_degree_condition_witness_weighted_valuation (φ : O →+* S) (π : L) (E : σ → Derivation k L L) (μ : ValuationSubring L → ℕ) (m : ℕ) (b : S) : Prop := ∃ g, type_g E μ m (fun _ => 1) g ∧ reduction_structure_residue_map_module_structure φ (π ^ m * g) b
def main_approximation_statement_valuation_ideal_approximation : Prop := ∀ (L S σ ι τ : Type) [Field L] [Field S] [Algebra dual_algebraic_closure_Q L] [Algebra dual_algebraic_closure_Q S] [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype τ] (O : ValuationSubring L) (φ : O →+* S)
  (i : σ) (u : σ → L) E (w : {j // j ≠ i} → S) (t : ι → S) (z : τ → S) (s : ℕ) (G : Submodule dual_algebraic_closure_Q L) (η : L) (q y : S), Function.Surjective φ → IsLocalHom φ →
  (∀ c : dual_algebraic_closure_Q, reduction_structure_residue_map_module_structure φ (algebraMap dual_algebraic_closure_Q L c) (algebraMap dual_algebraic_closure_Q S c)) → tangent_space_structure (k := dual_algebraic_closure_Q) u E → transcendence_basis_special_element dual_algebraic_closure_Q O u i → uniform_random_variable O (u i) → (∀ j, reduction_structure_residue_map_module_structure φ (u j.1) (w j)) →
  IsTranscendenceBasis dual_algebraic_closure_Q (Sum.elim t z) → 0 < s → G.FG → (∀ g ∈ G, g ∈ O) → q ≠ 0 → y ≠ 0 → reduction_structure_residue_map_module_structure φ (u i * η) y →
  (∀ x ∈ span dual_algebraic_closure_Q (insert 1 (range t)) ^ (card ι * (2 * s)) * span dual_algebraic_closure_Q (insert 1 (range z)) ^ ((card τ + 2) * s), ∃ g ∈ G, reduction_structure_residue_map_module_structure φ g (q * x)) →
    ∃ h ≠ 0, ∀ p ∈ insert 1 (range z), ∃ m, reduction_structure_residue_map_module_structure φ (u i * m) (h * p) ∧ ∀ U, derivation_on_ideal_derivation_extension_algebraic dual_algebraic_closure_Q U → ∀ a, ∀ β ≠ (0 : L), (∀ g ∈ G, cone_small_valuation E U (s * a) g (U.valuation β ^ s)) →
      cone_small_valuation E U ((s + 1) * a + 1) η (U.valuation β ^ (s + 1)) → cone_small_valuation E U (a + 1) m (U.valuation β)

theorem approximation_iteration_step (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (rel : derivation_approximation_framework.multivariate_polynomial_vanishing_condition) (differential_ideal_condition_holds_algebraic_independence_transfer_4 : derivation_approximation_framework.def_differential_ideal_condition) (local_hom_preserves_valuation : main_approximation_statement_valuation_ideal_approximation) [Algebra dual_algebraic_closure_Q k] [Fintype τ] [DecidableEq τ] {u : σ → L} {i : σ} {E : σ → Derivation k L L} (ε : {j // j ≠ i} ≃ τ) {v : τ → S}
    (value_group_s : Function.Surjective φ) (lo : IsLocalHom φ) (cs : ∀ c : k, reduction_structure_residue_map_module_structure φ (algebraMap k L c) (algebraMap k S c)) (f : tangent_space_structure u E) (un : uniform_random_variable O (u i)) (fatou_component : ∀ j, reduction_structure_residue_map_module_structure φ (u j.1) (v (ε j)))
    (bv : IsTranscendenceBasis k v) {μ : ValuationSubring L → ℕ} {z : τ → S} {g c : S} {a w m : ℕ} (m0 : 0 < m) (monotone_in_g_independence_valuation : field_extension_finitely_generated dual_algebraic_closure_Q k) (mu_is_nonzero : μ O = 0) (μ1 : ∀ U ≠ O, 0 < μ U)
    (fin2_to_int_embedding : IsTranscendenceBasis k z) (degree_bound_s : g ≠ 0) (c0 : c ≠ 0) (hw : ∀ j ≤ 1, ∃ c' ≠ 0, bounded_degree_condition_witness_weighted_valuation φ (u i) E μ (w + j) c')
    (hc : ∀ J, ∀ p ∈ span k (insert 1 (range z)) ^ J, bounded_degree_condition_witness_weighted_valuation φ (u i) E μ (a + m * J) (c * (g ^ J * p))) :
    ∃ h ≠ 0, ∀ p ∈ insert 1 (range z), bounded_degree_condition_witness_weighted_valuation φ (u i) E μ ((card τ + 3) * m + 1) (h * p) := by
  classical
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q k).injective
  have convolution_shift_identity_witt_vector_measure : ∀ {x x' b b'}, bounded_degree_condition_witness_weighted_valuation φ (u i) E μ x b → bounded_degree_condition_witness_weighted_valuation φ (u i) E μ x' b' → bounded_degree_condition_witness_weighted_valuation φ (u i) E μ (x + x') (b * b') := fun ⟨g, p, r⟩ ⟨g', p', r'⟩ =>
    ⟨g * g', by simpa only [mul_one] using ((differential_ideal_condition_holds_algebraic_independence_transfer_4 k L f.fg σ u E f μ _ _).2.2 g p).1 _ _ g' p', by rw [pow_add, mul_mul_mul_comm]; exact r.mul r'⟩
  have pow : ∀ {x b}, bounded_degree_condition_witness_weighted_valuation φ (u i) E μ x b → ∀ n, bounded_degree_condition_witness_weighted_valuation φ (u i) E μ (n * x) (b ^ n) := fun h n => by
    induction n with
    | zero => exact ⟨1, fun U _ ϖ _ => by simpa using pred_zero_iff.2 (map_one U.valuation).le, by simpa using reduction_structure_residue_map_module_structure.one_2⟩
    | succ n q =>
      rw [add_mul, one_mul, pow_succ]
      exact convolution_shift_identity_witt_vector_measure q h
  have sigma_tendsto_at_top : ∀ x, w * w ≤ x → ∃ b ≠ 0, bounded_degree_condition_witness_weighted_valuation φ (u i) E μ x b := fun x l => by
    obtain ⟨b, index_three, p⟩ := hw 0 zero_le_one
    obtain ⟨b', h_eq2, p'⟩ := hw 1 le_rfl
    obtain ⟨α, β, rfl⟩ : ∃ α β, x = α * (w + 0) + β * (w + 1) := by
      rcases w.eq_zero_or_pos with rfl | kronecker_delta_index
      · exact ⟨0, x, by simp⟩
      obtain ⟨α, e⟩ := Nat.exists_eq_add_of_le ((Nat.mod_lt x kronecker_delta_index).le.trans ((Nat.le_div_iff_mul_le kronecker_delta_index).2 l))
      refine ⟨α, x % w, (Nat.div_add_mod x w).symm.trans ?_⟩
      rw [e]
      ring
    exact ⟨_, mul_ne_zero (pow_ne_zero _ index_three) (pow_ne_zero _ h_eq2), convolution_shift_identity_witt_vector_measure (pow p α) (pow p' β)⟩
  let _ : Algebra dual_algebraic_closure_Q L := ((algebraMap k L).comp (algebraMap dual_algebraic_closure_Q k)).toAlgebra
  let _ : Algebra dual_algebraic_closure_Q S := ((algebraMap k S).comp (algebraMap dual_algebraic_closure_Q k)).toAlgebra
  have : IsScalarTower dual_algebraic_closure_Q k L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower dual_algebraic_closure_Q k S := .of_algebraMap_eq fun _ => rfl
  have carlson_lucks_construction : ∀ c : dual_algebraic_closure_Q, reduction_structure_residue_map_module_structure φ (algebraMap dual_algebraic_closure_Q L c) (algebraMap dual_algebraic_closure_Q S c) := fun c => cs _
  obtain ⟨ι, _, t, monomial_eval_polynomial_representation_degree⟩ := derivation_approximation_framework.adjoin_approximation_transfer.basis_2 monotone_in_g_independence_valuation
  obtain ⟨D, linear_combination_derivatives_root_height_bounds_3, -⟩ := (lifted_char_poly_eval dual_algebraic_closure_Q L (monotone_in_g_independence_valuation.trans f.fg) _ _ (transcendence_basis_glue monomial_eval_polynomial_representation_degree f.tb)).1
  have r := (rel dual_algebraic_closure_Q k L _ σ _ D E Function.Embedding.inr linear_combination_derivatives_root_height_bounds_3 f (Sum.forall.2 ⟨fun i _ => ⟨_, rfl⟩, fun i n => (n ⟨i, rfl⟩).elim⟩)).2
  have morphism_evaluation_at_points : ∀ j : {j : ι ⊕ σ // j ≠ .inr i}, reduction_structure_residue_map_module_structure φ (Sum.elim (algebraMap k L ∘ t) u j.1) ((Sum.elim (algebraMap k S ∘ t) v ∘ box_eqv ι ε) j) := by
    rintro ⟨a | b, h⟩
    · exact cs _
    · exact fatou_component ⟨b, _⟩
  generalize hA : (card τ + 3) * m = A
  obtain ⟨s, hs⟩ : ∃ s, s = w * w + a + 1 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, s * m = a + x := Nat.exists_eq_add_of_le (by nlinarith)
  obtain ⟨q, q0, hq⟩ := sigma_tendsto_at_top x (by nlinarith)
  have e_two_arg_function : 0 < A := hA ▸ Nat.mul_pos (Nat.succ_pos _) m0
  obtain ⟨y, y_is_nonzero, η, hη, ry⟩ := sigma_tendsto_at_top ((s + 1) * A + 1) (by nlinarith)
  obtain ⟨X, hX⟩ := ((fg_span (R := dual_algebraic_closure_Q) ((finite_range (algebraMap k S ∘ t)).insert 1)).pow (card ι * (2 * s))).mul ((fg_span (R := dual_algebraic_closure_Q) ((finite_range z).insert 1)).pow ((card τ + 2) * s))
  have : ∀ b : X, bounded_degree_condition_witness_weighted_valuation φ (u i) E μ (s * A) (q * (c * g ^ ((card τ + 2) * s)) * b) := fun b => by
    have := convolution_shift_identity_witt_vector_measure hq (hc ((card τ + 2) * s) b (mul_le (P := (span k (insert 1 (range z)) ^ ((card τ + 2) * s)).restrictScalars dual_algebraic_closure_Q).2 (fun _ p _ p' => by
      have := Submodule.mul_mem_mul ((restrictScalars_mem dual_algebraic_closure_Q _ _).1 (power_le_restrict_scalars (F := dual_algebraic_closure_Q) (U := (1 : Submodule k S)) (span_le.2 (insert_subset
        (show (1 : S) ∈ (1 : Submodule k S) from Submodule.one_le.1 le_rfl) (range_subset_iff.2 fun j => Submodule.algebraMap_mem (t j)))) _ p))
        ((restrictScalars_mem dual_algebraic_closure_Q _ _).1 (power_le_restrict_scalars (F := dual_algebraic_closure_Q) (U := span k (insert 1 (range z))) (span_le.2 (subset_span (R := k))) _ p'))
      rwa [one_pow, one_mul] at this) (hX.le (subset_span b.2))))
    rw [show x + (a + m * ((card τ + 2) * s)) = s * A by rw [← add_assoc, add_comm x, ← hx, ← hA]; ring] at this
    rwa [mul_assoc, mul_assoc]
  choose γ h1 h2 using this
  obtain ⟨h, h0, H⟩ := local_hom_preserves_valuation L S _ ι τ O φ (.inr i) _ D _ (algebraMap k S ∘ t) z s (span dual_algebraic_closure_Q (range fun b => u i ^ (s * A) * γ b)) (u i ^ ((s + 1) * A) * η) (q * (c * g ^ ((card τ + 2) * s))) y value_group_s lo carlson_lucks_construction linear_combination_derivatives_root_height_bounds_3
    (transcendence_basis_valuation_lt_one carlson_lucks_construction linear_combination_derivatives_root_height_bounds_3.tb un.2.1 morphism_evaluation_at_points ((transcendence_basis_glue monomial_eval_polynomial_representation_degree bv).1.comp _ (box_eqv ι ε).injective)) un morphism_evaluation_at_points (transcendence_basis_glue monomial_eval_polynomial_representation_degree fin2_to_int_embedding) (by omega) (fg_span (finite_range _))
    (fun b p => (O.valuation_le_one_iff b).1 (pred_zero_iff.1 ((span_le (p := pred_submodule D 0 1 dual_algebraic_closure_Q fun c => (carlson_lucks_construction c).1)).2 (range_subset_iff.2 fun b => pred_zero_iff.2 ((O.valuation_le_one_iff _).2 (h2 b).1)) p)))
    (mul_ne_zero q0 (mul_ne_zero c0 (pow_ne_zero _ degree_bound_s))) y_is_nonzero (by rwa [pow_succ', mul_assoc] at ry) fun b p => by
      rw [← hX] at p
      induction p using span_induction with
      | mem b p => exact ⟨_, subset_span ⟨⟨b, p⟩, rfl⟩, h2 ⟨b, p⟩⟩
      | zero => exact ⟨0, zero_mem _, O.zero_mem, (map_zero φ).trans (mul_zero _).symm⟩
      | add _ _ _ _ p p' =>
        obtain ⟨g, a, e⟩ := p
        obtain ⟨g', a', e'⟩ := p'
        exact ⟨g + g', add_mem a a', mul_add (R := S) _ _ _ ▸ e.add e'⟩
      | smul c _ _ p =>
        obtain ⟨g, a, e⟩ := p
        refine ⟨c • g, smul_mem _ c a, ?_⟩
        rw [mul_smul_comm, Algebra.smul_def, Algebra.smul_def]
        exact (carlson_lucks_construction c).mul e
  refine ⟨h, h0, fun p mp => ?_⟩
  obtain ⟨n, fin_n_vector, l⟩ := H p mp
  have pi_ne_zero_3 := un.1
  have e : u i ^ (A + 1) * (n / u i ^ A) = u i * n := by
    rw [pow_succ]
    field_simp
  refine ⟨n / u i ^ A, fun U d ϖ mk_element_from_family => ?_, e.symm ▸ fin_n_vector⟩
  by_cases o : U = O
  · subst o
    refine ⟨u, fun j => if h : j = i then h ▸ (U.valuation_le_one_iff _).1 un.2.1.le else (fatou_component ⟨j, h⟩).1, ?_⟩
    rw [show wronskian_det_derivation_valuation_bounds_6 E u = 1 from (congrArg _ (Matrix.ext f.dual)).trans Matrix.det_one, map_one, one_pow, mul_one, mu_is_nonzero, ceilDiv_zero, Nat.sub_zero, mul_comm, map_mul, map_pow]
    refine (mul_le_mul' (pow_le_pow_left' (un.2.2 ϖ mk_element_from_family.2.1) _) le_rfl).trans ?_
    rw [← map_pow, ← map_mul, e]
    exact (U.valuation_le_one_iff _).2 fin_n_vector.1
  · have p0 := μ1 U o
    have h_beta_3 : u i ^ A / ϖ ^ (A - A / μ U) ≠ 0 := div_ne_zero (pow_ne_zero _ pi_ne_zero_3) (pow_ne_zero _ mk_element_from_family.1)
    have d' : derivation_on_ideal_derivation_extension_algebraic dual_algebraic_closure_Q U := d.val_tendsto_inf
    have := (r U d _ _ _).1 (l U d' A _ h_beta_3 (fun b p => (span_le (p := pred_submodule D _ _ dual_algebraic_closure_Q d'.2)).2 (range_subset_iff.2 fun b =>
      (r U d _ _ _).2 (conditional_vector_value mk_element_from_family (h1 b U d ϖ mk_element_from_family) (nat_mul_ceil_div_inequality p0 s A))) p) ((r U d _ _ _).2 (conditional_vector_value mk_element_from_family (hη U d ϖ mk_element_from_family) ((nat_sub_ceil_div_one p0 _).trans_le (nat_mul_floor_div_inequality p0 _ A)))))
    rw [nat_sub_ceil_div_one p0, show n / u i ^ A * ϖ ^ (A - A / μ U) = (u i ^ A / ϖ ^ (A - A / μ U))⁻¹ * n by rw [inv_div]; ring]
    exact this.smul (by rw [← map_mul, inv_mul_cancel₀ h_beta_3, map_one])
end transcendence_main_conjectures.valuation_ideal_approx.C
