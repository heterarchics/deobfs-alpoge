import Proofs.valuation_aeval_bounds
import Proofs.derivation_transcendence_wronskian
import Proofs.diophantine_approximation_data
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.germ_extension_valuation
open MvPolynomial Filter reduction_valuation_roth E291425 height_chain_conjectures.approximation_germ_main
noncomputable section

theorem germ_field_hom_eventually_lifts {K F : Type} [Field K] [Field F] (f : K →+* F) (G : Finset (Germ germ_filter K)) :
    ∀ᶠ n in germ_filter, ∃ z : bounded_height_framework_2.V.pointed_stalk_hom (Germ germ_filter K) F, ∀ g ∈ G, g ∈ z.A ∧ z.val g = f (germ_rep g n) := by
  let ψ : MvPolynomial G ℤ →+* ℕ → K := eval₂Hom (Int.castRingHom _) fun g => germ_rep g.1
  have x : ∀ g : G, ψ (X g) = germ_rep g.1 := fun g => eval₂Hom_X' _ _ g
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian _ : (RingHom.ker ((block_map K).comp ψ)).FG)
  filter_upwards [(eventually_all_finset s).2 fun P hP => Germ.coe_eq.1 (show (ψ P : Germ germ_filter K) = ((0 : ℕ → K) : Germ germ_filter K)
    from RingHom.mem_ker.1 (hs ▸ Submodule.subset_span hP : P ∈ RingHom.ker ((block_map K).comp ψ)))] with n h
  have le : RingHom.ker ((block_map K).comp ψ) ≤ RingHom.ker (f.comp ((Pi.evalRingHom _ n).comp ψ)) :=
    hs ▸ Submodule.span_le.2 fun P hP => (congrArg f (h P hP)).trans f.map_zero
  obtain ⟨z, hz⟩ := boundary_divisor_structure.bounded_point_existence _ _ fun P h => le h
  refine ⟨z, fun g hg => ?_⟩
  obtain ⟨h1, h2⟩ := hz g (X ⟨g, hg⟩) 1 (by rw [map_one]; exact one_ne_zero) (by
    rw [map_one, mul_one]; exact ((congrArg (block_map K) (x ⟨g, hg⟩)).trans (germ_rep_coe_eq_id g)).symm)
  exact ⟨h1, h2.trans (by rw [map_one, div_one]; exact congrArg (fun p : ℕ → K => f (p n)) (x ⟨g, hg⟩))⟩

theorem germ_ring_hom_extension {K L : Type} [Field K] [Field L] (f : K →+* L) :
    ∃ φ : Germ germ_filter K →+* Germ germ_filter L, ∀ a, ∀ᶠ n in germ_filter, germ_rep (φ a) n = f (germ_rep a n) :=
  ⟨{ toFun := Germ.map f
     map_one' := congrArg (block_map L) (_root_.funext fun _ => f.map_one)
     map_zero' := congrArg (block_map L) (_root_.funext fun _ => f.map_zero)
     map_mul' := fun a b => Germ.inductionOn₂ a b fun _ _ => congrArg (block_map L) (_root_.funext fun _ => f.map_mul _ _)
     map_add' := fun a b => Germ.inductionOn₂ a b fun _ _ => congrArg (block_map L) (_root_.funext fun _ => f.map_add _ _) },
    fun a => germ_eq_seq_eventually_eq (f := fun n => f (germ_rep a n)) (congrArg (Germ.map f) (germ_rep_coe_eq_id a).symm)⟩

def polynomial_hom_add_variable : hermitian_complex_structure dual_algebraic_closure_Q 1 →ₐ[dual_algebraic_closure_Q] Polynomial dual_algebraic_closure_Q := aeval ![1, Polynomial.X]

theorem to_poly_hom_eval (G : hermitian_complex_structure dual_algebraic_closure_Q 1) (P : dual_algebraic_closure_Q) : (polynomial_hom_add_variable G).eval P = eval ![1, P] G :=
  (eval_commutes_with_aeval_reduction_valuation_roth _ P G).trans (congrArg (aeval · G) (_root_.funext fun i => by fin_cases i <;> simp))

theorem to_poly_hom_derivative (G : hermitian_complex_structure dual_algebraic_closure_Q 1) : (polynomial_hom_add_variable G).derivative = polynomial_hom_add_variable (pderiv 1 G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [polynomial_hom_add_variable]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    fin_cases i <;> simp [polynomial_hom_add_variable] <;> ring

theorem fin2_decompose {t : Fin 2 → dual_algebraic_closure_Q} (h : t 0 ≠ 0) : t = t 0 • ![1, t 1 / t 0] := by
  funext i
  fin_cases i
  · simp
  · simp [mul_div_cancel₀ _ h]

theorem homogeneous_eval_decompose {G : hermitian_complex_structure dual_algebraic_closure_Q 1} {e : ℕ} (h : G.IsHomogeneous e) {t : Fin 2 → dual_algebraic_closure_Q} (h0 : t 0 ≠ 0) :
    eval t G = t 0 ^ e * (polynomial_hom_add_variable G).eval (t 1 / t 0) := by rw [to_poly_hom_eval, ← eval_smul_homogeneous_height_chain_conjectures h, ← fin2_decompose h0]

theorem nonzero_homogeneous_to_poly {G : hermitian_complex_structure dual_algebraic_closure_Q 1} {e : ℕ} (h : G.IsHomogeneous e) (h0 : G ≠ 0) : polynomial_hom_add_variable G ≠ 0 := fun c =>
  mul_ne_zero (X_ne_zero 0) h0 (MvPolynomial.funext fun t => by
    rw [map_mul, eval_X, map_zero]
    by_cases z : t 0 = 0
    · rw [z, zero_mul]
    · rw [homogeneous_eval_decompose h z, c, Polynomial.eval_zero, mul_zero, mul_zero])

theorem jacobian_degree {k : Type} [Field k] {f : Fin 2 → hermitian_complex_structure k 2} (h : ∀ i, complex_structure_matrix (f i)) :
    (wronskian_2x2 f).IsHomogeneous ((f 0).totalDegree - 1 + ((f 1).totalDegree - 1)) :=
  ((h 0).2.pderiv.mul (h 1).2.pderiv).sub (add_comm ((f 1).totalDegree - 1) _ ▸ (h 1).2.pderiv.mul (h 0).2.pderiv)

def Core (m : ℕ → ℕ) (ι : ℕ → Fin 3 → hermitian_complex_structure dual_algebraic_closure_Q 1) : Prop :=
  ∀ (B : Type) [Fintype B] (f : B → Fin 2 → hermitian_complex_structure Q 2), (∀ β i, complex_structure_matrix (f β i)) →
    ∀ᶠ n in germ_filter, ∃ S : Finset dual_algebraic_closure_Q, S.card ≤ 7 * m n ∧ ∀ P, ((polynomial_hom_add_variable (ι n 0)).eval P ≠ 0 → ∃ β,
      eval (fun i => (polynomial_hom_add_variable (ι n i)).eval P) (swap_sum_components n (wronskian_2x2 (f β))) ≠ 0 ∧
        (Polynomial.X - Polynomial.C P) ^ 2 ∣ aeval (fun i => polynomial_hom_add_variable (ι n i)) (swap_sum_components n (f β 0 * f β 1))) → P ∈ S

variable (rational_point_extension : good_triple_properties) {m : ℕ → ℕ} {ι : ℕ → Fin 3 → hermitian_complex_structure dual_algebraic_closure_Q 1} {q : ℕ → hermitian_complex_structure dual_algebraic_closure_Q 2}
  (hp : ∀ n, homogeneous_prime_annihilator (m n) (ι n) (q n)) (hm : Tendsto m germ_filter atTop)
include rational_point_extension hp hm

theorem nz {F : hermitian_complex_structure Q 2} (h : complex_structure_matrix F) : ∀ᶠ n in germ_filter, aeval (fun i => polynomial_hom_add_variable (ι n i)) (swap_sum_components n F) ≠ 0 := by
  filter_upwards [trunc_preserves_property_eventually h, trunc_preserves_total_degree_eventually F, hm.eventually_gt_atTop F.totalDegree] with n h1 h2 h3
  rw [← comp_aeval]
  refine nonzero_homogeneous_to_poly (h1.2.aeval _ (hp n).hom.1) fun e => h3.not_ge ?_
  rw [← h2, ← (hp n).hom.2.totalDegree (hp n).prime.ne_zero]
  exact totalDegree_le_of_dvd_of_isDomain (((rational_point_extension dual_algebraic_closure_Q _ _ _ (hp n)).1 _ h1).1 e) h1.1

end
end height_chain_conjectures.germ_extension_valuation
