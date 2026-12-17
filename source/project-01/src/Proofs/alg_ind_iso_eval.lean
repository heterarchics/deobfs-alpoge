import Proofs.jacobian_ideal_equivalence
import Proofs.aeval_vanishing_factorization
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace height_chain_conjectures.bidegree_submodule
open MvPolynomial IntermediateField E291425 Matrix height_chain_conjectures.approximation_germ_main
open height_chain_conjectures.W (map_subst_x mv_map_commutes_with_up bijective_map_preserves eval_commutes_with_twisted_form up_eval_identity span_2 alg_hom_congruence)
open reduction_valuation_roth (witt_ideal)
noncomputable section
variable {κ K W : Type} [Field κ] [IsAlgClosed κ] [CharZero κ] [Field K] [IsAlgClosed K] [CharZero K] [Field W]
  [IsAlgClosed W] [CharZero W] [Algebra κ K] [Algebra K W] [Algebra κ W] [IsScalarTower κ K W]
  {f g : homogeneous_injective_system κ 2} {b m : ℕ} {ι : Fin 3 → hermitian_complex_structure K 1} {q : hermitian_complex_structure K 2} {t : Fin 2 → W} {x x' : Fin 3 → W}

theorem equiv_of_same_kernel (h : AlgebraicIndependent κ x) (h' : AlgebraicIndependent κ x') : ∃ τ : W ≃ₐ[κ] W, τ ∘ x = x' :=
  reduction_valuation_roth.D.equiv_of_same_kernel (by rw [witt_ideal, witt_ideal, (RingHom.injective_iff_ker_eq_bot _).1 h, (RingHom.injective_iff_ker_eq_bot _).1 h'])
theorem alg_ind_power_lift (w : galois_action_on_vanishing_forms) (d2 : 2 ≤ f.d) (h : AlgebraicIndependent κ x) {Q : hermitian_complex_structure W 2} (m : divisibility_condition_construction_data f b Q) (e : eval x Q = 0) :
    ∃ l, 0 < l ∧ (∃ x₀, AlgebraicIndependent κ x₀ ∧ (f.pow l).primrec_fst_of_tuple x₀ = x) ∧ ∀ x', AlgebraicIndependent κ x' →
      (f.pow l).primrec_fst_of_tuple x' = x → ∃ θ : W →ₐ[κ] W, Function.Bijective θ ∧ θ ∘ x = x' ∧ map_subst_x θ Q ∣ up W (f.pow l) Q := by
  obtain ⟨φ, hφ⟩ := equiv_of_same_kernel (x' := f.primrec_fst_of_tuple x) h (algebraicIndependent_iff.2 fun A z =>
    (map_eq_zero_iff _ f.pull_map_injective).1 (h.eq_zero_of_aeval_eq_zero _ ((f.pull_aeval_commute x A).trans z)))
  obtain ⟨l, integral_operator_analytic, hl⟩ := (w κ W f d2 b x h).2 φ (congrFun hφ) φ.bijective
  have a : ∀ l, ⇑((φ : W →ₐ[κ] W) ^ l) ∘ x = (f.pow l).primrec_fst_of_tuple x := fun l => by
    induction l with
    | zero => exact (f.pow_eval_iterate 0 x).symm
    | succ l ih => rw [pow_succ, homogeneous_injective_system.pow_succ_2, homogeneous_injective_system.compose_eval_morphism_pullback_composition, ← ih, poly_pair_commutes_with_algebra_map, ← hφ]; rfl
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : W ≃ₐ[κ] W, (Φ : W →ₐ[κ] W) = (φ : W →ₐ[κ] W) ^ l :=
    ⟨.ofBijective ((φ : W →ₐ[κ] W) ^ l) (by rw [AlgHom.coe_pow]; exact φ.bijective.iterate l), rfl⟩
  have a := a l
  rw [← hΦ] at a hl
  refine ⟨l, integral_operator_analytic, ⟨(Φ.symm : W →ₐ[κ] W) ∘ x, h.map' Φ.symm.injective,
    by rw [poly_pair_commutes_with_algebra_map, ← a]; exact funext fun i => Φ.symm_apply_apply _⟩, fun x' h' e' => ?_⟩
  obtain ⟨τ, rfl⟩ := equiv_of_same_kernel h h'
  have r : ⇑((τ.symm.trans Φ.symm : W ≃ₐ[κ] W) : W →ₐ[κ] W) ∘ x = x := funext fun i => Φ.symm_apply_eq.2
    (τ.symm_apply_eq.2 ((congrFun (e'.symm.trans (poly_pair_commutes_with_algebra_map _ (τ : W →ₐ[κ] W) x)) i).trans (congrArg τ (congrFun a i).symm)))
  have := map_dvd (map_subst_x (τ : W →ₐ[κ] W)) (hl _ (bijective_map_preserves (σ := (τ.symm.trans Φ.symm : W ≃ₐ[κ] W))
    (τ.symm.trans Φ.symm).bijective m) (by rw [← r, eval_commutes_with_twisted_form, e, map_zero])).1
  rw [mv_map_commutes_with_up, show map_subst_x (τ : W →ₐ[κ] W) (map ((Φ : W →ₐ[κ] W) : W →+* W) (map_subst_x ((τ.symm.trans Φ.symm : W ≃ₐ[κ] W) : W →ₐ[κ] W) Q))
    = Q from MvPolynomial.ext _ _ fun α => by simp [coeff_map], MvPolynomial.map_map] at this
  exact ⟨(τ : W →ₐ[κ] W).comp (τ.symm.trans Φ.symm : W ≃ₐ[κ] W), τ.bijective.comp (τ.symm.trans Φ.symm).bijective,
    funext fun i => congrArg τ (congrFun r i), this⟩

variable (κ) in
def E (s : Fin 2 → W) : hermitian_complex_structure W 1 →ₐ[κ] W := (aeval s).restrictScalars κ
theorem eval_hom_injective {A B : Fin 3 → hermitian_complex_structure W 1} (h : ∀ s, E κ s ∘ A = E κ s ∘ B) : A = B :=
  funext fun i => MvPolynomial.funext fun s => congrFun (h s) i
theorem eval_composition_formula (A : Fin 2 → hermitian_complex_structure W 1) (s : Fin 2 → W) : (E κ s ∘ fun i => aeval A (ι i)) = scaled_y0 ι fun k => eval s (A k) :=
  funext fun i => comp_aeval_apply A ((aeval s).restrictScalars K) (ι i)
theorem exists_power_divisibility (I : main_invariance_theorem) (B : good_triple_properties) (d2 : 2 ≤ f.d) (p : homogeneous_prime_annihilator m ι q) (w : divisibility_constraints_full f b ι) (ht : AlgebraicIndependent K t) :
    ∃ n, divisibility_at_point (W := W) (scaled_y0 ι) (f.pow n).to_matrix := by
  obtain ⟨n, ζ, h_periodic_root, h⟩ := exists_periodic_root_of_unity (W := W) d2 w 0 one_pos (J := scaled_y0 ι) fun s => by rw [pow_one, homogeneous_injective_system.pow_eval_iterate]; rfl
  obtain ⟨Δ, delta_ne_zero, hΔ⟩ := inj (W := W) I B p
  have U : ∀ z s : Fin 2 → W, (E κ s ∘ fun i => aeval (fun k => (C (z k) * X k : hermitian_complex_structure W 1)) (ι i)) = scaled_y0 ι (z * s) :=
    fun z s => (eval_composition_formula _ s).trans (congrArg _ (funext fun k => by simp))
  refine ⟨n, fun s i z => ?_⟩
  rw [← one_mul s, ← U]
  refine implies_loc _ _ ((U 1 s).trans (.trans (congrArg _ (funext fun k => ?_)) (U (Pi.mulSingle i ζ) s).symm))
    (eval_hom_injective (κ := κ) fun s => by rw [← poly_pair_commutes_with_algebra_map, ← poly_pair_commutes_with_algebra_map, U, U, h, one_mul]) fun c => h_periodic_root ?_
  · rcases eq_or_ne k i with rfl | c
    exacts [by simp [z], by simp [c]]
  · have := hΔ t (Pi.mulSingle i ζ * t) (mt (ht.eq_zero_of_aeval_eq_zero _) delta_ne_zero) (by rw [← U, ← c, U, one_mul])
    rw [Pi.mul_apply, Pi.mul_apply, mul_assoc, mul_assoc, mul_comm (t 1),
      mul_left_inj' (mul_ne_zero (ht.ne_zero 0) (ht.ne_zero 1))] at this
    revert this
    exact (Fin.forall_fin_two (p := fun i => (Pi.mulSingle i ζ : Fin 2 → W) 0 = (Pi.mulSingle i ζ : Fin 2 → W) 1 → ζ = 1)).2
      ⟨by simp, by simp [eq_comm]⟩ i
theorem from_avg (I : main_invariance_theorem) (B : good_triple_properties) (bound_n_H : galois_action_on_vanishing_forms) (d2 : 2 ≤ f.d) (p : homogeneous_prime_annihilator m ι q) (w : divisibility_constraints_full f b ι)
    (gen : ∀ G : hermitian_complex_structure κ 2, q ∣ map (algebraMap κ K) G → G = 0) (ht : AlgebraicIndependent K t) :
    ∃ (l : ℕ) (Z : Finset (hermitian_complex_structure κ 2)), 0 < l ∧ Z.Nonempty ∧ (∀ G ∈ Z, complex_structure_matrix G ∧ divisibility_at_point (W := W) (scaled_y0 ι) G) ∧
      ∀ y, (∀ G ∈ Z, eval y G = 0) ↔ ∀ G ∈ Z, eval ((f.pow l).primrec_fst_of_tuple y) G = 0 := by
  have hx : AlgebraicIndependent κ (scaled_y0 ι t) := algebraicIndependent_iff.2 fun H z => by
    obtain ⟨Z, a, c⟩ := triple_from_pair (κ := κ) (span_set (W := K) (S := Set.univ) p fun _ _ _ => trivial)
    have := ht.eq_zero_of_aeval_eq_zero _ ((comp_aeval_apply ι ((aeval t).restrictScalars κ) H).trans z)
    refine MvPolynomial.funext fun y => (c y (fun G u => ((a G u).1.1 (gen G (((B K m ι q p).1 _ (alg_hom_congruence _ (a G u).1).1).1
      (MvPolynomial.funext fun s => ?_)))).elim) H ?_).trans (map_zero _).symm
    · exact (aeval_bind₁ s _ _).trans ((aeval_map_algebraMap K _ _).trans
        (((a G u).2 _ ⟨s, trivial, rfl⟩).trans (map_zero _).symm))
    · rintro _ ⟨s, -, rfl⟩
      exact (comp_aeval_apply ι (E κ s) H).symm.trans (by rw [this, map_zero])
  have P0 := (B K m ι q p).2.2.2.1 W
  obtain ⟨l, integral_operator_analytic, ⟨x₀, h0, e0⟩, hl⟩ := alg_ind_power_lift (b := b) bound_n_H d2 hx ⟨P0.prime, (eval_2 P0).1, fun n => by
    obtain ⟨_, ι', q', e, a, p', -, k⟩ := w n
    have := eval_2 ((B K _ _ _ p').2.2.2.1 W)
    exact ⟨_, this.1, this.2.trans_le a, ((B W _ _ _ P0).1 _ ((span_2 W (f.pow n)).pull_preserves_irreducibility_and_degree this.1).1).1
      (MvPolynomial.funext fun s => (aeval_bind₁ s _ _).trans ((congrArg (eval · _) (algebra_map_compat_matrix_transform_vanishing ι s)).trans
        ((up_eval_identity _ _ _).trans (by rw [ev k, on p', map_zero]))))⟩⟩ (on p t)
  obtain ⟨_, ι', q', e, -, p', a, k⟩ := w l
  have e1 : 0 < e := Nat.pos_of_mul_pos_right ((pow_pos f.d_pos l).trans_le a)
  obtain ⟨u, hu⟩ := exists_root_extending_independent_tuple e1 t
  have span_decomposition_modular := fun x' a c => (hl x' a c).elim fun θ d => d.2.1 ▸ F_b_relation I B d2 p w p' l e1 (ev k) ht hu θ d.1 d.2.2 (d.2.1 ▸ c)
  obtain ⟨Z, term_one_x, total_scale⟩ := triple_from_pair (κ := κ) (span_set (W := W) (S := {s | ∃ i, s i = 0}) p fun c s a =>
    a.imp fun i z => by rw [Pi.smul_apply, z, smul_zero])
  have vS : ∀ H : hermitian_complex_structure κ 2, (∀ y ∈ scaled_y0 ι '' {s : Fin 2 → W | ∃ i, s i = 0}, aeval y H = 0) ↔ divisibility_at_point (W := W) (scaled_y0 ι) H := fun H =>
    Set.forall_mem_image.trans ⟨fun h s i z => h ⟨i, z⟩, fun h s z => z.elim (h s)⟩
  simp only [vS] at term_one_x total_scale
  obtain ⟨n, hn⟩ := exists_power_divisibility I B d2 p w ht
  refine ⟨l, Z, integral_operator_analytic, Finset.nonempty_iff_ne_empty.2 fun z => (f.pow n).nonzero_charzero (MvPolynomial.funext fun y =>
    (total_scale y (by simp [z]) _ hn).trans (map_zero _).symm), term_one_x, fun y => ⟨fun h G a => ?_, fun h G a => ?_⟩⟩
  · obtain ⟨j, aeval_ring_hom_transcendence_composite_result, -, h_main_implication⟩ := span_decomposition_modular x₀ h0 e0
    exact ((f.pow l).pull_aeval_commute y G).symm.trans (total_scale y h _ ((h_main_implication _).1 fun s i z => by
      rw [homogeneous_injective_system.pull_aeval_commute, aeval_ring_hom_transcendence_composite_result]; exact (term_one_x G a).2 _ i (by rw [Pi.pow_apply, z, zero_pow e1.ne'])))
  have ξ : ∀ s : Fin 2 → W, (E κ s ∘ fun i => aeval (fun k => (X k ^ e : hermitian_complex_structure W 1)) (ι i)) = scaled_y0 ι (s ^ e) :=
    fun s => (eval_composition_formula _ s).trans (congrArg _ (funext fun k => by simp))
  refine lift_2 (f.pow l) (E κ u) _ h0 (e0.trans (hu ▸ ξ u).symm) (E κ '' {s | ∃ i, s i = 0}) G (fun x' c c' => ?_) y
    fun G' c => total_scale _ h G' fun s i z => ?_
  · obtain ⟨j, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication⟩ := span_decomposition_modular x' c (c'.trans (hu ▸ ξ u))
    exact ⟨j, eval_hom_injective (κ := κ) fun s => (poly_pair_commutes_with_algebra_map _ _ _).symm.trans ((aeval_ring_hom_transcendence_composite_result s).trans (ξ s).symm), j_cusp_form_discriminant_decay, Set.forall_mem_image.2 fun s z =>
      (comp_aeval_apply _ _ _).trans (z.elim ((h_main_implication G).2 (term_one_x G a).2 s))⟩
  · obtain ⟨r, rfl⟩ := exists_root_extending_independent_tuple e1 s
    rw [← ξ]
    exact (comp_aeval_apply _ _ _).symm.trans (c _ ⟨r, ⟨i, eq_zero_of_pow_eq_zero z⟩, rfl⟩)

theorem pow (I : main_invariance_theorem) : conjecture_triple_galois_automorphism_implies_prime_proportionality := fun _ B bound_n_H _ κ K _ _ _ _ _ _ f d2 _ _ b m ι q φ G => by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap κ K).injective
  obtain ⟨W, _, _, _, t, ht⟩ : ∃ (W : Type) (_ : Field W) (_ : IsAlgClosed W) (_ : Algebra K W) (t : Fin 2 → W),
      AlgebraicIndependent K t := ⟨AlgebraicClosure (FractionRing (hermitian_complex_structure K 1)), _, inferInstance, inferInstance, _,
    (algebraicIndependent_X _ K).map' (f := IsScalarTower.toAlgHom K (hermitian_complex_structure K 1) _) 
      ((algebraMap (FractionRing (hermitian_complex_structure K 1)) _).injective.comp (IsFractionRing.injective (hermitian_complex_structure K 1) _))⟩
  haveI : CharZero W := charZero_of_injective_algebraMap (algebraMap K W).injective
  letI := ((algebraMap K W).comp (algebraMap κ K)).toAlgebra
  haveI : IsScalarTower κ K W := .of_algebraMap_eq fun _ => rfl
  by_contra h
  obtain ⟨M, ι₀, M0, p, e, w⟩ := normal_form G.subgroup_closure_from_finite_rank (not_exists.1 h)
  obtain ⟨l, Z, integral_operator_analytic, z0, term_one_x, total_scale⟩ := from_avg I B bound_n_H d2 p w G.gen ht
  have v : ∀ A ∈ Z, ∀ (s : Fin 2 → K) i, s i = 0 → aeval (scaled_y0 (ι 0) (M *ᵥ s)) A = 0 := fun A a s i z => by
    rw [← e, ← map_eq_zero (algebraMap K W), ← aeval_algebraMap_apply]
    exact (congrArg (aeval · A) (funext fun r => (aeval_algebraMap_apply W s (ι₀ r)).symm)).trans
      ((term_one_x A a).2 _ i ((congrArg _ z).trans (map_zero _)))
  obtain ⟨c, hc⟩ := G.one l Z integral_operator_analytic z0 (fun A a => (term_one_x A a).1) total_scale (M *ᵥ ![1, 0]) (M *ᵥ ![0, 1])
    (fun z => one_ne_zero (congrFun (eq_zero_of_mulVec_eq_zero M0 z) 0)) fun A a => ⟨v A a _ 1 rfl, v A a _ 0 rfl⟩
  rw [← mulVec_smul, ← sub_eq_zero, ← mulVec_sub] at hc
  simpa using congrFun (eq_zero_of_mulVec_eq_zero M0 hc) 1

end
end height_chain_conjectures.bidegree_submodule
