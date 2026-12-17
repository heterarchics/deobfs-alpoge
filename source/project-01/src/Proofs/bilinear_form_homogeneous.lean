import Proofs.ideal_saturation_main_2

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ideal_saturation_main_theorems.bilinear_form_homogeneous
variable {N p : ℕ} {A J : Type} [CommRing A]

def max_valuation (e : ℕ) (G : J → exponential_map_posdef N A) (ξ : Fin p → J → exponential_map_posdef N A) :
    (Fin N × Fin N × Fin N) ⊕ (J × Fin N) → Fin p ⊕ (Fin N × Fin N) → exponential_map_posdef N A
  | .inl _, .inl _ => 0
  | .inl a, .inr b => (if b = (a.1, a.2.1) then X a.2.2 ^ e else 0) - (if b = (a.1, a.2.2) then X a.2.1 ^ e else 0)
  | .inr a, .inl s => -(X a.2 ^ e * ξ s a.1)
  | .inr a, .inr b => if b.2 = a.2 then pderiv b.1 (G a.1) else 0

section
variable (e : ℕ) (G : J → exponential_map_posdef N A) (ξ : Fin p → J → exponential_map_posdef N A)

theorem bilinear_form_commutes_with_ring_map_bilinear_form_homogeneous {B : Type} [CommRing B] (φ : A →+* B) (a : (Fin N × Fin N × Fin N) ⊕ (J × Fin N))
    (b : Fin p ⊕ (Fin N × Fin N)) : map φ (max_valuation e G ξ a b) = max_valuation e (span_2 φ G) (fun s => span_2 φ (ξ s)) a b := by
  rcases a with a | a <;> rcases b with b | b <;> simp [max_valuation, span_2, apply_ite (map φ), pderiv_map]

theorem bilinear_form_inl_sum (g : Fin p ⊕ (Fin N × Fin N) → exponential_map_posdef N A) (i m m' : Fin N) :
    ∑ b, max_valuation e G ξ (.inl (i, m, m')) b * g b = X m' ^ e * g (.inr (i, m)) - X m ^ e * g (.inr (i, m')) := by
  simp only [max_valuation, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, zero_add, sub_mul, Finset.sum_sub_distrib, ite_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem bilinear_form_inr_sum (g : Fin p ⊕ (Fin N × Fin N) → exponential_map_posdef N A) (v : Fin p → A) (h : ∀ s, g (.inl s) = C (v s)) (j : J) (m : Fin N) :
    ∑ b, max_valuation e G ξ (.inr (j, m)) b * g b = ∑ i, pderiv i (G j) * g (.inr (i, m)) - X m ^ e * (∑ s, v s • ξ s) j := by
  simp only [max_valuation, Fintype.sum_sum_type, Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_apply, Pi.smul_apply, smul_eq_C_mul, h, Finset.mul_sum, neg_mul, Finset.sum_neg_distrib]
  rw [neg_add_eq_sub]
  exact congrArg _ (Finset.sum_congr rfl fun s _ => by ring)
end

theorem const {f : exponential_map_posdef N A} (h : f.IsHomogeneous 0) : ∃ a, f = C a :=
  ⟨_, totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 h.totalDegree_le)⟩

theorem hom {d e : ℕ} {F f : exponential_map_posdef N A} (h : F.IsHomogeneous d) (h' : f.IsHomogeneous (e + 1)) (i : Fin N) :
    (pderiv i F * f).IsHomogeneous (e + d) := by
  rcases d with _ | d
  · obtain ⟨a, rfl⟩ := const h
    rw [pderiv_C, zero_mul]
    exact isHomogeneous_zero _ _ _
  · have := (h.pderiv (i := i)).mul h'
    rwa [show d + 1 - 1 + (e + 1) = e + (d + 1) by omega] at this

theorem step_three (pointwise_subset_of_family_eq : saturation_axioms) {L : Type} [Field L] {d e₀ : ℕ} {G η : J → exponential_map_posdef N L} (hG : ∀ j, (G j).IsHomogeneous d)
    (hη : ∀ j, (η j).IsHomogeneous d) (reg : uniform_degree_saturation e₀ (gen G)) (h : schanuel_constants G η) :
    ∃ f : Fin N → Fin N → exponential_map_posdef N L, (∀ i m, (f i m).IsHomogeneous (e₀ + 1)) ∧
      (∀ i m m', X m' ^ e₀ * f i m - X m ^ e₀ * f i m' ∈ gen G) ∧
      ∀ j m, ∑ i, pderiv i (G j) * f i m - X m ^ e₀ * η j ∈ gen G := by
  obtain ⟨e, g, g1, g2, eta2_over_eta3_cubed⟩ := h
  obtain ⟨-, s2, -⟩ := pointwise_subset_of_family_eq N L (gen G)
  have a : ∀ i m, ∃ f : exponential_map_posdef N L, f.IsHomogeneous (e₀ + 1) ∧ ∀ l, X m ^ e₀ * g i l - X l ^ e * f ∈ saturation_2 (gen G) := fun i m => by
    refine (reg (e₀ + 1) (Nat.le_succ _)).2 e (fun l => X m ^ e₀ * g i l) (fun l => ?_) fun l l' => ?_
    · have := (isHomogeneous_X_pow m e₀).mul (g1 i l)
      rwa [show e₀ + (e + 1) = e + (e₀ + 1) by omega] at this
    · have := (saturation_2 (gen G)).mul_mem_left (X m ^ e₀) (g2 i l l')
      rwa [mul_sub, mul_left_comm, mul_left_comm (X m ^ e₀)] at this
  choose f f1 f2 using a
  have b : ∀ k, ∀ w : exponential_map_posdef N L, w.IsHomogeneous (e₀ + k) → (∀ l, X l ^ e * w ∈ saturation_2 (gen G)) → w ∈ gen G := fun k w h1 h2 =>
    (reg _ (Nat.le_add_right _ k)).1 w h1 (s2.le (show truncation_cone_approximation (saturation_2 (gen G)) w from fun l => ⟨e, h2 l⟩))
  refine ⟨f, f1, fun i m m' => b (e₀ + 1) _ (((isHomogeneous_X_pow m' e₀).mul (f1 i m)).sub
    ((isHomogeneous_X_pow m e₀).mul (f1 i m'))) fun l => ?_, fun j m => b d _ ((IsHomogeneous.sum _ _ _ fun i _ =>
      hom (hG j) (f1 i m) i).sub ((isHomogeneous_X_pow m e₀).mul (hη j))) fun l => ?_⟩
  · have := Ideal.sub_mem _ (Ideal.mul_mem_left _ (X m ^ e₀) (f2 i m' l)) (Ideal.mul_mem_left _ (X m' ^ e₀) (f2 i m l))
    convert this using 1
    ring
  · have := Ideal.sub_mem _ ((saturation_2 (gen G)).mul_mem_left (X m ^ e₀) (eta2_over_eta3_cubed j l))
      (Ideal.sum_mem _ fun i (_ : i ∈ Finset.univ) => Ideal.mul_mem_left _ (pderiv i (G j)) (f2 i m l))
    convert this using 1
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm (pderiv _ (G j))]
    ring

theorem density_zero_filter (pointwise_subset_of_family_eq : saturation_axioms) (gb : graded_system_axioms) (group_span_via_action : flatness_lift_property) (m_theorem : is_regular_at_valuation_homogeneous_polynomials_3) [IsDomain A] [CharZero A] [Fintype J] {d : ℕ}
    {E : Type} [Field E] (ι : A →+* E) (inj : Function.Injective ι) (G : J → exponential_map_posdef N A) (ξ : Fin p → J → exponential_map_posdef N A)
    (hG : ∀ j, (G j).IsHomogeneous d) (hξ : ∀ i j, (ξ i j).IsHomogeneous d)
    (h : ∀ v : Fin p → E, schanuel_constants (span_2 ι G) (∑ i, v i • span_2 ι (ξ i)) → v = 0) :
    local_holds_globally A fun L _ φ => ∀ v : Fin p → L, schanuel_constants (span_2 φ G) (∑ i, v i • span_2 φ (ξ i)) → v = 0 := by
  obtain ⟨e, u, u0, hu⟩ := m_theorem N A J G (fun _ => d) hG
  obtain ⟨q, z, term_one_x, u', h_in_span_3, hu'⟩ := group_span_via_action N A J _ _ G (fun _ => d) (max_valuation e G ξ) (Sum.elim (fun _ => 0) fun _ => e + 1) hG
  have z0 : ∀ t s, z t (.inl s) = 0 := fun t s => by
    have m : ∀ a, ∑ b, max_valuation e (span_2 ι G) (fun s => span_2 ι (ξ s)) a b * map ι (z t b) ∈ saturation_2 (gen (span_2 ι G)) := fun a => by
      have := Ideal.mem_map_of_mem (map ι) ((term_one_x t).2 a)
      rw [← ((gb N A J G).2.2.2 E ι).1, map_sum] at this
      simp only [map_mul, bilinear_form_commutes_with_ring_map_bilinear_form_homogeneous] at this
      exact (pointwise_subset_of_family_eq N E _).1 this
    choose a ha using fun s => const ((term_one_x t).1 (.inl s))
    have := h (fun s => ι (a s)) ⟨e, fun i l => map ι (z t (.inr (i, l))), fun i l => ((term_one_x t).1 (.inr (i, l))).map ι,
      fun i l l' => ?_, fun j l => ?_⟩
    · rw [ha, (map_eq_zero_iff ι inj).1 (congrFun this s), map_zero]
    · have := m (.inl (i, l, l'))
      rwa [bilinear_form_inl_sum] at this
    · have := m (.inr (j, l))
      rwa [bilinear_form_inr_sum e _ _ (fun b => map ι (z t b)) (fun s => ι (a s)) fun s => by rw [ha, map_C]] at this
  refine ⟨u * u', mul_ne_zero u0 h_in_span_3, fun L _ φ hφ v ratio_le_sum_cross => ?_⟩
  rw [map_mul] at hφ
  obtain ⟨f, f1, f2, pair_three_eq_not⟩ := step_three pointwise_subset_of_family_eq (d := d) (fun j => (hG j).map φ) (fun j => by
    rw [Finset.sum_apply]
    exact IsHomogeneous.sum _ _ _ fun i _ => by
      rw [Pi.smul_apply, smul_eq_C_mul]
      exact ((hξ i j).map φ).C_mul _) (hu L φ (left_ne_zero_of_mul hφ)) ratio_le_sum_cross
  obtain ⟨c, hc⟩ := hu' L φ (right_ne_zero_of_mul hφ) (Sum.elim (fun s => C (v s)) fun b => f b.1 b.2) (by
    rintro (s | b)
    · exact isHomogeneous_C _ _
    · exact f1 _ _) (by
    simp only [bilinear_form_commutes_with_ring_map_bilinear_form_homogeneous]
    rintro (⟨i, l, l'⟩ | ⟨j, l⟩)
    · rw [bilinear_form_inl_sum]
      exact f2 i l l'
    · rw [bilinear_form_inr_sum e _ _ _ v fun s => rfl]
      exact pair_three_eq_not j l)
  funext s
  have := hc (.inl s)
  simp only [z0, map_zero, mul_zero, Finset.sum_const_zero] at this
  exact C_eq_zero.1 this

end ideal_saturation_main_theorems.bilinear_form_homogeneous

namespace ideal_saturation_main_theorems

theorem graded_system_lift_implication_chain : saturation_axioms → graded_system_axioms → flatness_lift_property → is_regular_at_valuation_homogeneous_polynomials_3 → linear_independence_descent := by
  intro pointwise_subset_of_family_eq gb group_span_via_action m_theorem N d p E J _ _ _ G₀ poly_family hd h
  obtain ⟨S, hS⟩ : ∃ S, S = Subring.closure {c | ∃ j α, c = (G₀ j).coeff α ∨ ∃ i, c = (poly_family i j).coeff α} := ⟨_, rfl⟩
  have up : ∀ f : exponential_map_posdef N E, (∀ α, f.coeff α ∈ S) → ∃ f' : exponential_map_posdef N S, map S.subtype f' = f := fun f hf =>
    mem_range_map_iff_coeffs_subset.2 fun c hc => by
      obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨⟨_, hf α⟩, rfl⟩
  choose G₁ hG using fun j => up (G₀ j) fun α => hS.ge (Subring.subset_closure ⟨j, α, .inl rfl⟩)
  choose ξ₁ hξ using fun i j => up (poly_family i j) fun α => hS.ge (Subring.subset_closure ⟨j, α, .inr ⟨i, rfl⟩⟩)
  have e1 : span_2 S.subtype G₁ = G₀ := funext hG
  have e2 : ∀ i, span_2 S.subtype (ξ₁ i) = poly_family i := fun i => funext (hξ i)
  obtain ⟨u, u0, hu⟩ := bilinear_form_homogeneous.density_zero_filter pointwise_subset_of_family_eq gb group_span_via_action m_theorem (d := d) S.subtype S.subtype_injective G₁ ξ₁
    (fun j => .of_map S.subtype_injective (hG j ▸ (hd j).1))
    (fun i j => .of_map S.subtype_injective (hξ i j ▸ (hd j).2 i)) (by simpa only [e1, e2] using h)
  refine ⟨{(u : E)⁻¹}, Set.finite_singleton _, fun A _ ι G ξ inj hT c1 c2 L _ φ v ratio_le_sum_cross => ?_⟩
  have le : S ≤ ι.range := hS.le.trans (Subring.closure_le.2 (by
    rintro _ ⟨j, α, rfl | ⟨i, rfl⟩⟩
    · exact ⟨(G j).coeff α, by rw [← c1, span_2, coeff_map]⟩
    · exact ⟨(ξ i j).coeff α, by rw [← c2, span_2, coeff_map]⟩))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : S →+* A, ι.comp ψ = S.subtype := by
    let e := RingEquiv.ofBijective ι.rangeRestrict ⟨fun a b x => inj (congrArg Subtype.val x), ι.rangeRestrict_surjective⟩
    exact ⟨e.symm.toRingHom.comp (Subring.inclusion le),
      RingHom.ext fun a => congrArg Subtype.val (e.apply_symm_apply (Subring.inclusion le a))⟩
  have tr : ∀ (F : J → exponential_map_posdef N A) (F₁ : J → exponential_map_posdef N S), span_2 ι F = span_2 S.subtype F₁ → span_2 (φ.comp ψ) F₁ = span_2 φ F := fun F F₁ x =>
    funext fun j => by
      have : map ψ (F₁ j) = F j := map_injective ι inj (by rw [map_map, hψ]; exact (congrFun x j).symm)
      rw [span_2, span_2, ← map_map, this]
  obtain ⟨a, ha⟩ := hT rfl
  have un : ψ u * a = 1 := inj (by
    rw [map_mul, ha, map_one, show ι (ψ u) = u from RingHom.congr_fun hψ u]
    exact mul_inv_cancel₀ fun x => u0 (Subtype.ext x))
  refine hu L (φ.comp ψ) (left_ne_zero_of_mul_eq_one (b := φ a) ?_) v ?_
  · rw [RingHom.comp_apply, ← map_mul, un, map_one]
  · simpa only [tr G G₁ (c1.trans e1.symm), fun i => tr (ξ i) (ξ₁ i) ((c2 i).trans (e2 i).symm)] using ratio_le_sum_cross

end ideal_saturation_main_theorems
