import Proofs.flat_solution_system

noncomputable section
namespace bounded_height_framework.Flat
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.algebraic_number_theory_minkowski

namespace witt_poly_evaluation

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type}

theorem eval2_commutes_with_ring_hom_witt_poly_evaluation {A B σ : Type} [CommRing A] [CommRing B] (k : A →+* B) (g : σ → A)
    (f : MvPolynomial σ ℤ) : k (eval₂ (Int.castRingHom A) g f) = eval₂ (Int.castRingHom B) (k ∘ g) f := by
  rw [eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem coeff_of_p_eq_X (l : ι) (j : ℕ) :
    (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff j = if h : j < n then X ⟨(l, j), h⟩ else 0 := rfl

theorem ev_of_lifted_var {S : Type} [CommRing S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (z : tree_truncation_data p ι S) (v : tree_node_tree_pullback_submodule fun _ : ι => n) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) z (X v) = (z v.1.1).coeff v.1.2 := by
  simp [ev]

theorem ev_coeff_equals_aeval_coeff (z : ι → witt_vector_over_Zp p) (f : MvPolynomial ι ℤ) {j : ℕ} (hj : j < n) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) z ((symbol p n f).coeff j) = (aeval z f).coeff j := by
  have h1 : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) z ((symbol p n f).coeff j) =
      (WittVector.map (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) z).toRingHom (symbol p n f)).coeff j :=
    (WittVector.map_coeff _ _ _).symm
  have key : ∀ w : witt_vector_over_Zp p, w.coeff j = (WittVector.truncate (p := p) n w).coeff ⟨j, hj⟩ := fun w =>
    (WittVector.coeff_truncate w ⟨j, hj⟩).symm
  rw [h1, key, key (aeval z f), symbol, eval2_commutes_with_ring_hom_witt_poly_evaluation, eval2_commutes_with_ring_hom_witt_poly_evaluation, aeval_def, algebraMap_int_eq,
    eval2_commutes_with_ring_hom_witt_poly_evaluation]
  congr 2
  funext l
  ext i
  simp only [Function.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, coeff_of_p_eq_X, dif_pos i.2]
  exact ev_of_lifted_var z ⟨(l, i), i.2⟩

theorem eq_coeff_zero_pow_p (f : MvPolynomial ι ℤ) : def_witt_coeff_power p n f =
    eval₂ (Int.castRingHom _) (fun l => (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff 0 ^ p ^ (n - 1)) f := by
  rw [def_witt_coeff_power, map_stab, aeval_def, eval₂_map]
  congr 1

theorem ev_witt_poly_coeff_zero (hn : 0 < n) (z : ι → witt_vector_over_Zp p) (f : MvPolynomial ι ℤ) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) z (def_witt_coeff_power p n f) = (aeval z f).coeff 0 ^ p ^ (n - 1) := by
  haveI : CharP (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).injective p
  have h1 : (aeval z f).coeff 0 ^ p ^ (n - 1) =
      iterateFrobenius (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p (n - 1) (WittVector.constantCoeff (aeval z f)) := by
    rw [iterateFrobenius_def]
    rfl
  have h2 := eval2_commutes_with_ring_hom_witt_poly_evaluation (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) z).toRingHom
    (fun l => (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff 0 ^ p ^ (n - 1)) f
  rw [h1, eq_coeff_zero_pow_p, aeval_def, algebraMap_int_eq, eval2_commutes_with_ring_hom_witt_poly_evaluation, eval2_commutes_with_ring_hom_witt_poly_evaluation]
  refine h2.trans ?_
  congr 1
  funext l
  change ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) z ((teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff 0 ^ p ^ (n - 1)) =
    iterateFrobenius (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p (n - 1) ((z l).coeff 0)
  rw [map_pow, coeff_of_p_eq_X, dif_pos hn, iterateFrobenius_def]
  exact congrArg (· ^ p ^ (n - 1)) (ev_of_lifted_var z ⟨(l, 0), hn⟩)

theorem ev_vanishes_on_ideal {κ : Type} {k : ℕ} {ρ : κ → MvPolynomial ι ℤ} (z : ι → witt_vector_over_Zp p) (hz : ∀ i, aeval z (ρ i) = 0)
    {P : combinatorial_structure_probabilistic_independence_bounds_2 p n ι} (hP : P ∈ symbol_ideal_submodule p n k ρ) : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) z P = 0 := by
  have hle : symbol_ideal_submodule p n k ρ ≤ LinearMap.ker (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) z).toLinearMap := by
    rw [symbol_ideal_submodule]
    refine Submodule.mul_le.2 fun a ha b _ => ?_
    rw [evaluation_submodule_bounded_height_framework, Submodule.mem_map] at ha
    obtain ⟨G, hG, rfl⟩ := ha
    rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_mul, AlgHom.toLinearMap_apply]
    have hcomp : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) z (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n)
        (fun i => symbol p n (ρ i)) G) = aeval (fun _ => (0 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) G := by
      rw [ev, ← AlgHom.comp_apply, ev, comp_aeval]
      congr 2
      funext v
      exact (ev_coeff_equals_aeval_coeff (n := n) (j := v.1.2) z (ρ v.1.1) v.2).trans (by rw [hz, WittVector.zero_coeff])
    rw [hcomp, aeval_zero', Algebra.algebraMap_self, RingHom.id_apply]
    have h0 : constantCoeff G = 0 := by
      rw [constantCoeff_eq]
      by_contra h
      have hs := ((mem_restrictSupport_iff _).1 hG.1) (mem_support_iff.2 h)
      simp [degree_2] at hs
      exact absurd hs (by norm_num)
    rw [h0, zero_mul]
  exact hle hP

theorem ev_extends_consistent {Φ Ψ : Type} (z' : Ext ι Φ Ψ → witt_vector_over_Zp p) (P : combinatorial_structure_probabilistic_independence_bounds_2 p n ι) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ => n) z' (cast_succ_2 p n P) = ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) (fun l => z' (.inl l)) P := by
  have h : (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ => n) z').comp
      (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) fun l => teichm_ller_lift p (fun _ : Ext ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl l)) =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) fun l => z' (.inl l) := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply, ev_of_lifted_var, coeff_of_p_eq_X, dif_pos v.2, ev_of_lifted_var]
    exact ev_of_lifted_var z' _
  exact AlgHom.congr_fun h P

end witt_poly_evaluation

theorem flat_module_main : witt_poly_evaluation := by
  intro p _ n k ι κ ρ z hn
  exact ⟨fun f => witt_poly_evaluation.ev_witt_poly_coeff_zero hn z f, fun f j hj => witt_poly_evaluation.ev_coeff_equals_aeval_coeff z f hj,
    fun hz P hP => witt_poly_evaluation.ev_vanishes_on_ideal z hz hP, fun Φ Ψ z' P => witt_poly_evaluation.ev_extends_consistent z' P⟩

end bounded_height_framework.Flat
