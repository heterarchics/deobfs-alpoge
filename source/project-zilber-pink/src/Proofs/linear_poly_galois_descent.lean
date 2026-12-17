import Proofs.p_adic_l_function_data

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.G
open Polynomial Filter
open p_adic_galois_framework (fixed_weight_structure fixing_group is_good_embedding_p_adic_galois_framework p_adic_field_data)

def linear_combination_of_evaluations {ι A : Type} [Fintype ι] [CommRing A] (v : ι → A) : MvPolynomial ι A := ∑ a, .monomial (.single a 1) (v a)
theorem linear_poly_map_commutes {ι A B : Type} [Fintype ι] [CommRing A] [CommRing B] (f : A →+* B) (v : ι → A) :
    MvPolynomial.map f (linear_combination_of_evaluations v) = linear_combination_of_evaluations (f ∘ v) := by simp [linear_combination_of_evaluations]
theorem linear_poly_coeff_single_variable {ι A : Type} [Fintype ι] [CommRing A] (v : ι → A) (a : ι) : (linear_combination_of_evaluations v).coeff (.single a 1) = v a := by
  classical simp [linear_combination_of_evaluations, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finsupp.single_left_inj]
theorem conj {R O : Subring ℂ} (alg : ∀ a : ℂ, IsAlgebraic R a) {G : Subgroup fixed_weight_structure} (fx : ∀ σ ∈ G, ∀ r ∈ R, σ r = r)
    (st : ∀ σ ∈ G, ∀ a ∈ O, σ a ∈ O) (cl : ∀ τ : fixed_weight_structure, (∀ F : Finset ℂ, ∃ σ ∈ G, ∀ a ∈ F, σ a = τ a) → τ ∈ G) {Ω : Type} [CommRing Ω]
    [IsDomain Ω] (s s' : O →+* Ω) (h : ∀ a : O, (∀ σ ∈ G, σ a = a) → s a = s' a) :
    ∃ σ ∈ G, ∀ a a' : O, σ a = a' → s a' = s' a := by
  classical
  have fin : ∀ a : ℂ, (Set.range fun σ : G => σ.1 a).Finite := fun a => (alg a).elim fun P k => (P.rootSet_finite ℂ).subset
    (Set.range_subset_iff.2 fun σ => mem_rootSet.2 ⟨k.1, (aeval_algHom_apply (⟨σ.1.toRingHom, fun r => fx σ σ.2 r r.2⟩ : ℂ →ₐ[R] ℂ)
      a P).trans (by rw [k.2, map_zero])⟩)
  obtain ⟨r, hr⟩ : ∃ r : G → O →+* O, ∀ σ a, (r σ a : ℂ) = σ.1 a := ⟨fun σ => σ.1.toRingHom.restrict O O (st σ σ.2), fun _ _ => rfl⟩
  have : ∀ F : Finset O, ∃ σ : G, ∀ a ∈ F, s (r σ a) = s' a := fun F => by
    obtain ⟨T, hT⟩ := ((Set.Finite.pi' fun a : F => (fin a).preimage (Subtype.val_injective (p := (· ∈ O))).injOn).subset
      (Set.range_subset_iff.2 fun σ a => ⟨σ, (hr σ a).symm⟩)).exists_finset
    have m : ∀ σ, ∀ v ∈ T, r σ ∘ v ∈ T := fun σ v m => ((hT v).1 m).elim fun τ e => (hT _).2 ⟨σ * τ, funext fun a =>
      Subtype.ext (by rw [← e, Function.comp, hr, hr, hr]; rfl)⟩
    have k : ∀ {B : Type} [CommRing B] (f : O →+* B), (∏ v ∈ T, (X - C (linear_combination_of_evaluations v))).map (MvPolynomial.map f) =
        ∏ v ∈ T, (X - C (linear_combination_of_evaluations (f ∘ v))) := fun f => by simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, linear_poly_map_commutes]
    have e := (k s).symm.trans (.trans (Polynomial.ext fun i => MvPolynomial.ext _ _ fun μ => by
      simp only [coeff_map, MvPolynomial.coeff_map]
      refine h _ fun σ g => (hr ⟨σ, g⟩ _).symm.trans (congrArg _ ?_)
      rw [← MvPolynomial.coeff_map, ← coeff_map, k, Finset.prod_nbij' (r ⟨σ, g⟩ ∘ ·) (r ⟨σ, g⟩⁻¹ ∘ ·) (m _) (m _)
        (fun v _ => funext fun a => Subtype.ext (by rw [Function.comp, Function.comp, hr, hr]; exact σ.symm_apply_apply _))
        (fun v _ => funext fun a => Subtype.ext (by rw [Function.comp, Function.comp, hr, hr]; exact σ.apply_symm_apply _))
        (g := fun v => X - C (linear_combination_of_evaluations v)) fun _ _ => rfl]) (k s'))
    replace e := congrArg (eval (linear_combination_of_evaluations (s' ∘ Subtype.val))) e
    simp only [eval_prod, eval_sub, eval_X, eval_C] at e
    obtain ⟨v, m, z⟩ := Finset.prod_eq_zero_iff.1 (e.trans (Finset.prod_eq_zero ((hT Subtype.val).2
      ⟨1, funext fun a => Subtype.ext (hr 1 a)⟩) (sub_self _)))
    obtain ⟨σ, rfl⟩ := (hT v).1 m
    exact ⟨σ, fun a u => by simpa only [linear_poly_coeff_single_variable] using! congrArg (·.coeff (.single ⟨a, u⟩ 1)) (sub_eq_zero.1 z).symm⟩
  choose σ hσ using this
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop : Filter (Finset O))
  choose t _ ht using fun a => (U.eventually_exists_mem_iff (P := fun b F => (σ F).1 a = b) (fin a)).1
    (.of_forall fun F => ⟨_, ⟨σ F, rfl⟩, rfl⟩)
  have relation_B_unique : ∀ {a b}, (∀ᶠ F in U, (σ F).1 a = b) → t a = b := fun k => ((ht _).and k).exists.elim fun _ e => e.1.symm.trans e.2
  let τ : ℂ →ₐ[R] ℂ := ⟨⟨⟨⟨t, relation_B_unique (.of_forall fun _ => map_one _)⟩, fun a b => relation_B_unique (((ht a).and (ht b)).mono fun _ e => by
    rw [map_mul, e.1, e.2])⟩, relation_B_unique (.of_forall fun _ => map_zero _), fun a b => relation_B_unique (((ht a).and (ht b)).mono fun _ e => by
      rw [map_add, e.1, e.2])⟩, fun c => relation_B_unique (.of_forall fun F => fx _ (σ F).2 c c.2)⟩
  have : Algebra.IsAlgebraic R ℂ := ⟨alg⟩
  exact ⟨.ofBijective τ.toRingHom (Algebra.IsAlgebraic.algHom_bijective τ), cl _ fun F => ((eventually_all_finset F).2 fun a _ =>
    ht a).exists.elim fun K e => ⟨_, (σ K).2, e⟩, fun a a' e => ((ht a).and ((eventually_ge_atTop {a}).filter_mono hU)).exists.elim
      fun F k => (congrArg s (Subtype.ext ((hr _ _).trans (k.1.trans e)))).symm.trans (hσ F a (k.2 (Finset.mem_singleton_self a)))⟩
variable {p : ℕ} [Fact p.Prime] {u : p_adic_field_data p} {e : PowerSeries u.W →+* ℂ} {O : Subring ℂ}
theorem lift_matrix_invariance (A : is_good_embedding_p_adic_galois_framework u e O) {σ : fixed_weight_structure} (h : σ ∈ fixing_group e) : ∀ a ∈ O, σ a ∈ O := fun a m => (A.int _).2
  (((A.int a).1 m).map (⟨σ.toRingHom, fun ⟨_, f, k⟩ => k ▸ h f⟩ : ℂ →ₐ[e.range] ℂ))

theorem complement_mul_mu : strong_lift_property := fun p _ u e t O _ A _ s s' h => conj A.alg (G := ⟨⟨⟨tower_fixed_subgroup u e t, fun {a b} x y => ⟨fun f =>
    (congrArg a (y.1 f)).trans (x.1 f), fun j => (congrArg a (y.2 j)).trans (x.2 j)⟩⟩, fun _ => rfl, fun _ => rfl⟩, fun {a} x =>
      ⟨fun f => a.symm_apply_eq.2 (x.1 f).symm, fun j => a.symm_apply_eq.2 (x.2 j).symm⟩⟩) (fun _ x _ ⟨f, k⟩ => k ▸ x.1 f)
  (fun _ x => lift_matrix_invariance A x.1) (fun _ k => ⟨fun f => (k {e f}).elim fun _ x => (x.2 _ (Finset.mem_singleton_self _)).symm.trans (x.1.1 f),
    fun j => (k {t j}).elim fun _ x => (x.2 _ (Finset.mem_singleton_self _)).symm.trans (x.1.2 j)⟩) s s' h

end almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.G
