import Proofs.lattice_quotient_structure
import Proofs.weighted_homogeneous_coeff_map
import Proofs.proportional_stability_cover
import Proofs.alg_closure_automorphisms
import Proofs.galois_fixed_subfield

set_option linter.unusedSectionVars false
namespace vanishing_ideal_cone_geometry

open MvPolynomial galois_stabilizer_arithmetic
variable {α β J κ : Type} [Finite J] [Finite κ] {ι : J → Type} [∀ j, Finite (ι j)]
namespace polynomial_coefficient_mapping

variable {A B Ω σ M : Type}

end polynomial_coefficient_mapping

open polynomial_coefficient_mapping

theorem entropy_admissibility.congr {A Ω : Type} [CommRing A] [Field Ω] {e : A →+* Ω} {x : α → ∀ j, ι j → Ω}
    {y : α → κ → Ω} (h : entropy_admissibility e x y) {x' : β → ∀ j, ι j → Ω} {y' : β → κ → Ω}
    (k : ∀ b, ∃ a, (∀ j, ∃ c : Ω, c ≠ 0 ∧ x' b j = c • x a j) ∧ ∃ c : Ω, y a = c • y' b) :
    entropy_admissibility e x' y' := by
  intro b₀
  choose a h1 h2 using k
  choose c c0 hc using h1
  obtain ⟨p, d, p1, p2, two_pow_le_ack_three⟩ := h (a b₀)
  refine ⟨p, d, p1, fun e => p2 (funext fun i => ?_), fun b => ?_⟩
  · exact (mul_eq_zero.1 ((loc_scale _ (p1 i) (hc b₀)).symm.trans (congrFun e i))).resolve_left
      (prod_pow_ne_zero d (c0 b₀))
  · obtain ⟨u, hu⟩ := two_pow_le_ack_three (a b)
    obtain ⟨v, boolean_component_weight⟩ := h2 b
    refine ⟨(d.prod fun j n => c b j ^ n) * (u * v), funext fun i => ?_⟩
    rw [loc_scale _ (p1 i) (hc b), congrFun hu i, boolean_component_weight]
    simp [mul_assoc]

theorem entropy_admissibility.nsmul_map_descent (k : intermediate_field_Q_galois_stabilizer_arithmetic) {x : α → ∀ j, ι j → algebraic_closure_Q_galois_stabilizer_arithmetic} {y : α → κ → algebraic_closure_Q_galois_stabilizer_arithmetic}
    (h : entropy_admissibility (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) x y) (hg : ∀ (g : stabilizer_of_intermediate_field k) a, ∃ b,
      (∀ j, ∃ c : algebraic_closure_Q_galois_stabilizer_arithmetic, c ≠ 0 ∧ (fun i => g.1 (x b j i)) = c • x a j) ∧
        ∃ c : algebraic_closure_Q_galois_stabilizer_arithmetic, (fun i => g.1 (y b i)) = c • y a) : entropy_admissibility (algebraMap k algebraic_closure_Q_galois_stabilizer_arithmetic) x y := by
  classical
  intro a₀
  obtain ⟨p, d, p1, p2, two_pow_le_ack_three⟩ := h a₀
  have := Fintype.ofFinite κ
  obtain ⟨L, _, r, h₁, h₂⟩ := ideal_theory_valuation.exists_map_embedding (Finset.univ.biUnion fun i => (p i).coeffs)
  have m : ∀ i m, (p i).coeff m ∈ L := fun i m => by
    by_cases e : (p i).coeff m = 0
    · rw [e]; exact zero_mem _
    · exact h₁ _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
        coeff_mem_coeffs m e⟩)
  let I := (r.comp (stabilizer_of_intermediate_field k).subtype).range
  have := Fintype.ofFinite I
  choose s hs using fun q : I => q.2
  have e1 : ∀ q (z : L), (s q).1 z = q.1 z := fun q z => by rw [← hs q]; exact (h₂ _ z).symm
  have tr : ∀ z : L, ∑ q : I, (q.1 z : algebraic_closure_Q_galois_stabilizer_arithmetic) ∈ k := fun z => ideal_theory_prime.fixed_point_in_subfield k fun g => by
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft ⟨r g.1, g, rfl⟩) _ _ fun q => (h₂ _ _).symm
  let V : I → α → κ → algebraic_closure_Q_galois_stabilizer_arithmetic := fun q a i =>
    eval₂ ((s q).1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (fun t => x a t.1 t.2) (p i)
  have key : ∀ (t : L) a i, eval₂ (algebraMap k algebraic_closure_Q_galois_stabilizer_arithmetic) (fun t => x a t.1 t.2)
      (map_coeff_ring_hom (fun z => if h : z ∈ L then (⟨_, tr (t * ⟨z, h⟩)⟩ : k) else 0) (p i)) =
      ∑ q : I, V q a i * q.1 t := fun t a i => by
    rw [eval2_map_mv_polynomial]
    simp only [V, eval₂_eq, dif_pos (m i _), Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    change (∑ q : I, _) * _ = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, IntermediateField.coe_mul, ← e1 q ⟨_, m i n⟩]
    change _ = (s q).1 _ * _ * _
    ring
  obtain ⟨i, hi⟩ := Function.ne_iff.1 p2
  obtain ⟨t, ht⟩ : ∃ t : L, ∑ q : I, V q a₀ i * q.1 t ≠ 0 := by
    by_contra! H
    let χ : I → L →* algebraic_closure_Q_galois_stabilizer_arithmetic := fun q => (L.val : L →* algebraic_closure_Q_galois_stabilizer_arithmetic).comp (q.1 : L →* L)
    have inj : Function.Injective χ := fun q q' e => Subtype.ext (AlgEquiv.ext fun z =>
      Subtype.ext (DFunLike.congr_fun e z))
    refine hi (Eq.trans ?_ (Fintype.linearIndependent_iff.1
      ((linearIndependent_monoidHom L algebraic_closure_Q_galois_stabilizer_arithmetic).comp χ inj) (fun q => V q a₀ i)
      (funext fun z => by simpa [χ] using H z) 1))
    simp only [V, eval₂_eq]
    exact Finset.sum_congr rfl fun n _ => congrArg (· * _) (e1 1 ⟨_, m i n⟩).symm
  have law : ∀ q a, ∃ c : algebraic_closure_Q_galois_stabilizer_arithmetic, V q a = c • y a := fun q a => by
    obtain ⟨b, h1, v, boolean_component_weight⟩ := hg (s q) a
    choose c c0 hc using h1
    obtain ⟨u, hu⟩ := two_pow_le_ack_three b
    refine ⟨(d.prod fun j n => c j ^ n)⁻¹ * ((s q).1 u * v), funext fun i => ?_⟩
    have e2 := eval₂_comp_left ((s q).1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) (fun t => x b t.1 t.2) (p i)
    have eval_rename_sum_inr_eq_aeval_map := loc_scale ((s q).1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (p1 i) hc
    rw [congrFun hu i, RingHom.comp_id, Pi.smul_apply, smul_eq_mul, map_mul] at e2
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq₀ (prod_pow_ne_zero d c0), mul_assoc]
    exact (e2.trans eval_rename_sum_inr_eq_aeval_map).symm.trans (congrArg _ (congrFun boolean_component_weight i))
  refine ⟨fun i => map_coeff_ring_hom _ (p i), d, fun i => map_coeff_preserves_weighted_homogeneity _ (p1 i),
    fun e => ht ((key t a₀ i).symm.trans (congrFun e i)), fun a => ?_⟩
  choose c hc using fun q => law q a
  refine ⟨∑ q : I, c q * q.1 t, funext fun i => ?_⟩
  rw [key, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hc, Pi.smul_apply, smul_eq_mul, mul_right_comm]

end vanishing_ideal_cone_geometry
