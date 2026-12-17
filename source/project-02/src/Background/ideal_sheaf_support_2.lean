import Mathlib
import Background.smooth_subscheme_covering
import Background.affine_space_evaluation
import Background.affine_open_ideal_vars
import Background.smooth_etale_schemes
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_pullback

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem option_bind_filter_some_iff {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    {o : Option (Fin n)} {j : Fin n}
    (h : o.bind (fun ring_int_embedding => if P ring_int_embedding then none else some ring_int_embedding) = some j) : o = some j ∧ ¬ P j := by
  cases o with
  | none => simp at h
  | some ring_int_embedding =>
    by_cases hb : P ring_int_embedding
    · simp [hb] at h
    · simp [hb] at h
      subst h
      exact ⟨rfl, hb⟩

private theorem option_bind_filter_none_iff {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    {o : Option (Fin n)} {j : Fin n} (hg : o = some j)
    (h : o.bind (fun ring_int_embedding => if P ring_int_embedding then none else some ring_int_embedding) = none) : P j := by
  subst hg
  by_contra hb
  simp [hb] at h

private theorem ideal_sheaf_top_iff_all_top {X : Scheme.{u}} (I : X.IdealSheafData)
    (h : ∀ W : X.affineOpens, I.ideal W = ⊤) : I = ⊤ := by
  have h_sum_elim_eq_2 : I.ideal = (⊤ : X.IdealSheafData).ideal := by
    funext W
    have htop : (⊤ : X.IdealSheafData).ideal W = ⊤ := rfl
    rw [h W, htop]
  exact Scheme.IdealSheafData.ext h_sum_elim_eq_2

private theorem ideal_sheaf_support_affine_char {X : Scheme.{u}} (I : X.IdealSheafData)
    {x : ↥X} {U : X.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) :
    x ∈ I.support ↔ ∀ f ∈ I.ideal ⟨U, hU⟩, x ∉ X.basicOpen f := by
  have h0 : x ∈ I.support ↔
      x ∈ X.zeroLocus (↑(I.ideal ⟨U, hU⟩) : Set Γ(X, U)) :=
    Scheme.IdealSheafData.mem_support_iff_of_mem hx
  rw [h0, Scheme.mem_zeroLocus_iff]
  exact Iff.rfl

private theorem basic_open_mem_iff_not_in_prime {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (f : Γ(X, U)) (x : ↥U) :
    (x : ↥X) ∈ X.basicOpen f ↔ f ∉ (hU.primeIdealOf x).asIdeal := by
  have h2 : (AlgebraicGeometry.IsAffineOpen.fromSpec hU).base
      (AlgebraicGeometry.IsAffineOpen.primeIdealOf hU x) = (x : ↥X) :=
    AlgebraicGeometry.IsAffineOpen.fromSpec_primeIdealOf hU x
  have h1 : AlgebraicGeometry.IsAffineOpen.fromSpec hU ⁻¹ᵁ X.basicOpen f
      = PrimeSpectrum.basicOpen f :=
    AlgebraicGeometry.IsAffineOpen.fromSpec_preimage_basicOpen hU f
  constructor
  · intro hx
    have hmem : AlgebraicGeometry.IsAffineOpen.primeIdealOf hU x
        ∈ AlgebraicGeometry.IsAffineOpen.fromSpec hU ⁻¹ᵁ X.basicOpen f := by
      show (AlgebraicGeometry.IsAffineOpen.fromSpec hU).base
        (AlgebraicGeometry.IsAffineOpen.primeIdealOf hU x) ∈ X.basicOpen f
      rw [h2]
      exact hx
    rw [h1] at hmem
    exact (PrimeSpectrum.mem_basicOpen f _).mp hmem
  · intro hx
    have hmem : AlgebraicGeometry.IsAffineOpen.primeIdealOf hU x ∈ PrimeSpectrum.basicOpen f :=
      (PrimeSpectrum.mem_basicOpen f _).mpr hx
    rw [← h1] at hmem
    have h3 : (AlgebraicGeometry.IsAffineOpen.fromSpec hU).base
        (AlgebraicGeometry.IsAffineOpen.primeIdealOf hU x) ∈ X.basicOpen f := hmem
    rw [h2] at h3
    exact h3

private theorem support_of_span_singleton {X : Scheme.{u}} (I : X.IdealSheafData) {x : ↥X}
    {U : X.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) (g : Γ(X, U))
    (hI : I.ideal ⟨U, hU⟩ = Ideal.span {g}) (hg : x ∉ X.basicOpen g) : x ∈ I.support := by
  rw [ideal_sheaf_support_affine_char I hU hx]
  intro f hf
  rw [hI, Ideal.mem_span_singleton] at hf
  obtain ⟨a, rfl⟩ := hf
  have hle : X.basicOpen (g * a) ≤ X.basicOpen g := by
    rw [Scheme.basicOpen_mul]
    exact inf_le_left
  exact fun hc => hg (hle hc)

private theorem support_section_in_prime_ideal {X : Scheme.{u}} (I : X.IdealSheafData) {x : ↥X}
    {U : X.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) (g : Γ(X, U))
    (hI : I.ideal ⟨U, hU⟩ = Ideal.span {g}) (hs : x ∈ I.support) :
    g ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h := (ideal_sheaf_support_affine_char I hU hx).mp hs g
    (by rw [hI]; exact Ideal.mem_span_singleton_self g)
  by_contra hc
  exact h ((basic_open_mem_iff_not_in_prime hU g ⟨x, hx⟩).mpr hc)

private theorem subscheme_base_in_support_ideal_sheaf_smooth_resolution_2 {W : Scheme.{u}} (Z : W.IdealSheafData)
    (z : ↥Z.subscheme) : Z.subschemeι.base z ∈ Z.support := by
  have h : Z.subschemeι.base z ∈ Set.range Z.subschemeι.base := ⟨z, rfl⟩
  rwa [Scheme.IdealSheafData.range_subschemeι] at h

private theorem ideal_sheaf_top_on_basic_open {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (I : X.IdealSheafData) (f : Γ(X, U))
    (hI : I.ideal ⟨U, hU⟩ = Ideal.span {f}) {V : X.Opens} (h_decomp_component : V ≤ X.basicOpen f) :
    ideal_sheaf_data_restrict I V = ⊤ := by
  have h_exists_5 : X.basicOpen f ≤ U := X.basicOpen_le f
  have hVU : V ≤ U := h_decomp_component.trans h_exists_5
  rw [ideal_sheaf_data_restrict_eq_comap]
  refine ideal_sheaf_top_iff_all_top _ ?_
  intro h_cubic_bound_12
  have e : (h_cubic_bound_12 : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ U := fun x _ => hVU x.2
  have e' : (h_cubic_bound_12 : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ X.basicOpen f := fun x _ => h_decomp_component x.2
  rw [Scheme.IdealSheafData.comap_ideal_span I V.ι ⟨U, hU⟩ h_cubic_bound_12 e {f} hI,
    Set.image_singleton, Ideal.span_singleton_eq_top]
  have hfac : V.ι.appLE U (h_cubic_bound_12 : (V.toScheme).Opens) e
      = X.presheaf.map (homOfLE h_exists_5).op ≫
        V.ι.appLE (X.basicOpen f) (h_cubic_bound_12 : (V.toScheme).Opens) e' := by
    rw [Scheme.Hom.map_appLE]
  have hcp : ((X.presheaf.map (homOfLE h_exists_5).op ≫
        V.ι.appLE (X.basicOpen f) (h_cubic_bound_12 : (V.toScheme).Opens) e').hom) f
      = (V.ι.appLE (X.basicOpen f) (h_cubic_bound_12 : (V.toScheme).Opens) e').hom
          ((X.presheaf.map (homOfLE h_exists_5).op).hom f) := rfl
  rw [hfac, hcp]
  exact IsUnit.map _ (X.toRingedSpace.isUnit_res_basicOpen f)

private def complement_index (m : ℕ) (S : Finset (Fin m)) (t : Fin m) : Option (Fin (m - S.card)) :=
  if h : t ∈ S then none else some (Classical.choose (fin_compl_order_embedding_surjective_onto_compl m S h))

private theorem complement_index_of_not_mem (m : ℕ) (S : Finset (Fin m)) (t : Fin m) :
    complement_index m S t =
      if h : t ∈ S then none else some (Classical.choose (fin_compl_order_embedding_surjective_onto_compl m S h)) :=
  rfl

private theorem complement_index_iff (m : ℕ) (S : Finset (Fin m)) {t : Fin m}
    {j : Fin (m - S.card)} : complement_index m S t = some j ↔ fin_compl_order_embedding m S j = t := by
  constructor
  · intro h
    by_cases ht : t ∈ S
    · rw [complement_index_of_not_mem, dif_pos ht] at h
      simp at h
    · rw [complement_index_of_not_mem, dif_neg ht] at h
      have hj : Classical.choose (fin_compl_order_embedding_surjective_onto_compl m S ht) = j := Option.some.inj h
      have hspec := Classical.choose_spec (fin_compl_order_embedding_surjective_onto_compl m S ht)
      rw [hj] at hspec
      exact hspec
  · intro h
    have ht : t ∉ S := by
      rw [← h]
      exact fin_compl_order_embedding_notin_S m S j
    rw [complement_index_of_not_mem, dif_neg ht]
    have hspec := Classical.choose_spec (fin_compl_order_embedding_surjective_onto_compl m S ht)
    have heq : Classical.choose (fin_compl_order_embedding_surjective_onto_compl m S ht) = j :=
      (fin_compl_order_embedding m S).injective (by rw [hspec, h])
    rw [heq]

private theorem bind_some_implies_preimage (m : ℕ) (S : Finset (Fin m)) (o : Option (Fin m))
    (j : Fin (m - S.card)) (h : o.bind (complement_index m S) = some j) :
    o = some (fin_compl_order_embedding m S j) := by
  cases o with
  | none => simp at h
  | some t =>
    have h' : complement_index m S t = some j := h
    rw [(complement_index_iff m S).mp h']

private theorem bind_none_implies_none (m : ℕ) (S : Finset (Fin m)) (o : Option (Fin m))
    (hnot : ∀ t, o = some t → t ∉ S) (h : o.bind (complement_index m S) = none) : o = none := by
  cases o with
  | none => rfl
  | some t =>
    exfalso
    have h' : complement_index m S t = none := h
    rw [complement_index_of_not_mem, dif_neg (hnot t rfl)] at h'
    simp at h'

section Pullback

variable {Y Y' : Scheme.{u}} {k : Type u} [Field k] {p : Y ⟶ Spec (CommRingCat.of k)}
  {V : Y.Opens} {n : ℕ}

theorem etale_restrict_compatibility (c : tale_chart_data p V n) (f : Y' ⟶ Y)
    [IsOpenImmersion f] :
    (morphismRestrict f V ≫ c.map) ≫ affine_space_structure_morphism k n = (f ⁻¹ᵁ V).ι ≫ (f ≫ p) := by
  rw [Category.assoc, c.tale_chart_commute, ← Category.assoc, morphismRestrict_ι, Category.assoc]

theorem etale_restrict_is_etale (c : tale_chart_data p V n) (f : Y' ⟶ Y) [IsOpenImmersion f] :
    Etale (morphismRestrict f V ≫ c.map) := by
  have h0 : IsOpenImmersion (morphismRestrict f V ≫ V.ι) := by
    rw [morphismRestrict_ι]
    infer_instance
  have h1 : IsOpenImmersion (morphismRestrict f V) :=
    IsOpenImmersion.of_comp (morphismRestrict f V) V.ι
  have h2 : Etale c.map := c.etale_map
  have h3 : Etale (morphismRestrict f V) := inferInstance
  infer_instance

def tale_chart_data.tale_data_pullback (c : tale_chart_data p V n) (f : Y' ⟶ Y) [IsOpenImmersion f] :
    tale_chart_data (f ≫ p) (f ⁻¹ᵁ V) n :=
  ⟨morphismRestrict f V ≫ c.map, etale_restrict_compatibility c f,
    etale_restrict_is_etale c f⟩

theorem tale_chart_data.tale_data_pullback_map_eq (c : tale_chart_data p V n) (f : Y' ⟶ Y)
    [IsOpenImmersion f] :
    (c.tale_data_pullback f).map = morphismRestrict f V ≫ c.map :=
  rfl

private theorem ideal_sheaf_comap_etale_data (c : tale_chart_data p V n)
    (f : Y' ⟶ Y) [IsOpenImmersion f] (D : Y.IdealSheafData) (S : Finset (Fin n))
    (h : ideal_sheaf_data_restrict D V = c.pullback_ideal S) :
    ideal_sheaf_data_restrict (D.comap f) (f ⁻¹ᵁ V) = (c.tale_data_pullback f).pullback_ideal S := by
  have h1 : (c.tale_data_pullback f).pullback_ideal S
      = (c.pullback_ideal S).comap (morphismRestrict f V) := by
    rw [tale_chart_data.pullback_ideal_eq, tale_chart_data.pullback_ideal_eq,
      tale_chart_data.tale_data_pullback_map_eq, Scheme.IdealSheafData.comap_comp]
  rw [h1, ← h, ideal_sheaf_data_restrict_eq_comap, ideal_sheaf_data_restrict_eq_comap, ← Scheme.IdealSheafData.comap_comp,
    ← morphismRestrict_ι, Scheme.IdealSheafData.comap_comp]

end Pullback

theorem ideal_sheaf_top_comap {Y Y' : Scheme.{u}} (f : Y' ⟶ Y) (V : Y.Opens)
    (D : Y.IdealSheafData) (h : ideal_sheaf_data_restrict D V = ⊤) :
    ideal_sheaf_data_restrict (D.comap f) (f ⁻¹ᵁ V) = ⊤ := by
  have h1 : ideal_sheaf_data_restrict (D.comap f) (f ⁻¹ᵁ V)
      = (ideal_sheaf_data_restrict D V).comap (morphismRestrict f V) := by
    rw [ideal_sheaf_data_restrict_eq_comap, ideal_sheaf_data_restrict_eq_comap, ← Scheme.IdealSheafData.comap_comp,
      ← morphismRestrict_ι, Scheme.IdealSheafData.comap_comp]
  rw [h1, h, Scheme.IdealSheafData.comap_top]

theorem continuous_irreducible_extension {α : Type*} {β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {A O : Set α} {g : α → β} {C : Set β} (hA : IsIrreducible A)
    (hO : IsOpen O) (a_in_o : (A ∩ O).Nonempty) (hg : Continuous g) (hC : IsClosed C)
    (h : g '' (A ∩ O) ⊆ C) : g '' A ⊆ C := by
  have hsub : A ⊆ closure (A ∩ O) := by
    intro x hx
    rw [mem_closure_iff]
    intro u hu hxu
    obtain ⟨z, hz⟩ := hA.2 u O hu hO ⟨x, hx, hxu⟩ a_in_o
    exact ⟨z, hz.2.1, hz.1, hz.2.2⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 : g x ∈ g '' closure (A ∩ O) := ⟨x, hsub hx, rfl⟩
  exact closure_minimal h hC (image_closure_subset_closure_image hg h1)

section Normalize

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}

theorem tale_data_local_refinement (F : List X.IdealSheafData) (y : ↥X) (U : X.Opens)
    (hU : IsAffineOpen U) (hyU : y ∈ U) {n : ℕ} (c : tale_chart_data p U n) (γ : ℕ → Option (Fin n))
    (hdesc : ∀ i, ∀ hi : i < F.length,
      (γ i = none → ideal_sheaf_data_restrict (F[i]'hi) U = ⊤) ∧
        ∀ j, γ i = some j → ideal_sheaf_data_restrict (F[i]'hi) U = c.pullback_ideal {j})
    (hinj : ∀ i i', i < F.length → i' < F.length → ∀ j, γ i = some j → γ i' = some j → i = i') :
    ∃ (U' : X.Opens) (hU' : IsAffineOpen U') (hy' : y ∈ U') (n' : ℕ)
      (c' : tale_chart_data p U' n') (γ' : ℕ → Option (Fin n')),
      (∀ i, ∀ hi : i < F.length,
        (γ' i = none → ideal_sheaf_data_restrict (F[i]'hi) U' = ⊤) ∧
          ∀ j, γ' i = some j → ideal_sheaf_data_restrict (F[i]'hi) U' = c'.pullback_ideal {j}) ∧
      (∀ i i', i < F.length → i' < F.length → ∀ j, γ' i = some j → γ' i' = some j → i = i') ∧
      (∀ i, i < F.length → ∀ j, γ' i = some j →
        c'.mv_polynomial_var_image j ∈ (hU'.primeIdealOf ⟨y, hy'⟩).asIdeal) := by
  classical
  set axiomatic_witness_structure : Finset (Fin n) :=
    Finset.univ.filter (fun j => c.mv_polynomial_var_image j ∉ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal) with h_filter_not_in
  have volume_zero : ∀ j : Fin n, j ∈ axiomatic_witness_structure ↔ c.mv_polynomial_var_image j ∉ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    intro j
    rw [h_filter_not_in]
    simp
  set t : Γ(X, U) := ∏ j ∈ axiomatic_witness_structure, c.mv_polynomial_var_image j with t_def
  have ht : t ∉ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    have hmem : ∀ j ∈ axiomatic_witness_structure, c.mv_polynomial_var_image j ∈ Ideal.primeCompl (hU.primeIdealOf ⟨y, hyU⟩).asIdeal :=
      fun j hj => (volume_zero j).mp hj
    have H_product_rule := Submonoid.prod_mem (Ideal.primeCompl (hU.primeIdealOf ⟨y, hyU⟩).asIdeal) hmem
    rw [← t_def] at H_product_rule
    exact H_product_rule
  have hUt : IsAffineOpen (X.basicOpen t) := hU.basicOpen t
  have hle : X.basicOpen t ≤ U := X.basicOpen_le t
  have hy' : y ∈ X.basicOpen t := (basic_open_mem_iff_not_in_prime hU t ⟨y, hyU⟩).mpr ht
  have h_basic_open_le_3 : ∀ j ∈ axiomatic_witness_structure, X.basicOpen t ≤ X.basicOpen (c.mv_polynomial_var_image j) := by
    intro j hj
    have hsplit : t = c.mv_polynomial_var_image j * ∏ i ∈ axiomatic_witness_structure.erase j, c.mv_polynomial_var_image i := by
      rw [t_def]
      exact (Finset.mul_prod_erase axiomatic_witness_structure (fun i => c.mv_polynomial_var_image i) hj).symm
    rw [hsplit, Scheme.basicOpen_mul]
    exact inf_le_left
  refine ⟨X.basicOpen t, hUt, hy', n, c.restrict_embedding_to_smaller_subalgebra hle,
    fun i => (γ i).bind (fun ring_int_embedding => if ring_int_embedding ∈ axiomatic_witness_structure then none else some ring_int_embedding), ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hA, hB⟩ := hdesc i hi
    constructor
    · intro hnone
      have h_twisted_none : (γ i).bind (fun ring_int_embedding => if ring_int_embedding ∈ axiomatic_witness_structure then none else some ring_int_embedding) = none := hnone
      by_cases hg : γ i = none
      · exact section_top_restriction_top _ hle (hA hg)
      · obtain ⟨ring_int_embedding, hj0⟩ := Option.ne_none_iff_exists'.mp hg
        have hb : ring_int_embedding ∈ axiomatic_witness_structure := option_bind_filter_none_iff (fun aeval_ring_hom_transcendence_composite_result => aeval_ring_hom_transcendence_composite_result ∈ axiomatic_witness_structure) hj0 h_twisted_none
        have h_ideal_vanishes : (F[i]'hi).ideal ⟨U, hU⟩ = Ideal.span {c.mv_polynomial_var_image ring_int_embedding} := by
          rw [c.ideal_sheaf_data_span hU _ _ (hB ring_int_embedding hj0), Finset.coe_singleton,
            Set.image_singleton]
        exact ideal_sheaf_top_on_basic_open hU _ (c.mv_polynomial_var_image ring_int_embedding) h_ideal_vanishes (h_basic_open_le_3 ring_int_embedding hb)
    · intro j hj
      have hj' : (γ i).bind (fun ring_int_embedding => if ring_int_embedding ∈ axiomatic_witness_structure then none else some ring_int_embedding) = some j := hj
      obtain ⟨hg, hb⟩ := option_bind_filter_some_iff (fun aeval_ring_hom_transcendence_composite_result => aeval_ring_hom_transcendence_composite_result ∈ axiomatic_witness_structure) hj'
      exact section_restriction_compat hle c _ _ (hB j hg)
  · intro i i' hi hi' j hj hj'
    have h_val_lt_one_3 : (γ i).bind (fun ring_int_embedding => if ring_int_embedding ∈ axiomatic_witness_structure then none else some ring_int_embedding) = some j := hj
    have h_j_eq_comp : (γ i').bind (fun ring_int_embedding => if ring_int_embedding ∈ axiomatic_witness_structure then none else some ring_int_embedding) = some j := hj'
    exact hinj i i' hi hi' j (option_bind_filter_some_iff (fun aeval_ring_hom_transcendence_composite_result => aeval_ring_hom_transcendence_composite_result ∈ axiomatic_witness_structure) h_val_lt_one_3).1
      (option_bind_filter_some_iff (fun aeval_ring_hom_transcendence_composite_result => aeval_ring_hom_transcendence_composite_result ∈ axiomatic_witness_structure) h_j_eq_comp).1
  · intro i hi j hj
    obtain ⟨_, hB⟩ := hdesc i hi
    have hj' : (γ i).bind (fun ring_int_embedding => if ring_int_embedding ∈ axiomatic_witness_structure then none else some ring_int_embedding) = some j := hj
    obtain ⟨hg, hb⟩ := option_bind_filter_some_iff (fun aeval_ring_hom_transcendence_composite_result => aeval_ring_hom_transcendence_composite_result ∈ axiomatic_witness_structure) hj'
    have aeval_in_k0 : c.mv_polynomial_var_image j ∈ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
      by_contra hcon
      exact hb ((volume_zero j).mpr hcon)
    have h_ideal_eq_span : (F[i]'hi).ideal ⟨U, hU⟩ = Ideal.span {c.mv_polynomial_var_image j} := by
      rw [c.ideal_sheaf_data_span hU _ _ (hB j hg), Finset.coe_singleton, Set.image_singleton]
    have y_not_in_basic_open : y ∉ X.basicOpen (c.mv_polynomial_var_image j) := fun hc =>
      (basic_open_mem_iff_not_in_prime hU (c.mv_polynomial_var_image j) ⟨y, hyU⟩).mp hc aeval_in_k0
    have h_y_in_support : y ∈ (F[i]'hi).support :=
      support_of_span_singleton _ hU hyU (c.mv_polynomial_var_image j) h_ideal_eq_span y_not_in_basic_open
    have h_ideal_mem_2 : (F[i]'hi).ideal ⟨X.basicOpen t, hUt⟩
        = Ideal.span {(c.restrict_embedding_to_smaller_subalgebra hle).mv_polynomial_var_image j} := by
      rw [(c.restrict_embedding_to_smaller_subalgebra hle).ideal_sheaf_data_span hUt _ _
        (section_restriction_compat hle c _ _ (hB j hg)), Finset.coe_singleton,
        Set.image_singleton]
    exact support_section_in_prime_ideal _ hUt hy' _ h_ideal_mem_2 h_y_in_support

end Normalize

section section_name_49

variable {W : Scheme.{u}} {k : Type u} [Field k]

theorem tale_data_on_subscheme_open (q : W ⟶ Spec (CommRingCat.of k))
    (E : List W.IdealSheafData) (Z : W.IdealSheafData) (morphism_evaluation_at_points : locally_generated_by_chart q Z E)
    (T : Z.subscheme.Opens)
    (hcomp : ∀ D ∈ E, ∀ C ∈ irreducibleComponents ↥T.toScheme,
      ¬ ((T.ι ≫ Z.subschemeι).base '' C ⊆ (D.support : Set ↥W)))
    (y : ↥T.toScheme) :
    ∃ (U : T.toScheme.Opens) (_ : IsAffineOpen U) (_ : y ∈ U) (n : ℕ)
      (c : tale_chart_data (T.ι ≫ (Z.subschemeι ≫ q)) U n) (γ : ℕ → Option (Fin n)),
      (∀ i, ∀ hi : i < E.length,
        (γ i = none → ideal_sheaf_data_restrict ((E[i]'hi).comap (T.ι ≫ Z.subschemeι)) U = ⊤) ∧
          ∀ j, γ i = some j →
            ideal_sheaf_data_restrict ((E[i]'hi).comap (T.ι ≫ Z.subschemeι)) U = c.pullback_ideal {j}) ∧
      (∀ i i', i < E.length → i' < E.length → ∀ j, γ i = some j → γ i' = some j → i = i') := by
  classical
  have hbase : ∀ z : ↥T.toScheme,
      (T.ι ≫ Z.subschemeι).base z = Z.subschemeι.base (T.ι.base z) := fun _ => rfl
  have hcont : Continuous fun z : ↥T.toScheme => (T.ι ≫ Z.subschemeι).base z :=
    (T.ι ≫ Z.subschemeι).base.hom.continuous
  have hw : Z.subschemeι.base (T.ι.base y) ∈ Z.support := subscheme_base_in_support_ideal_sheaf_smooth_resolution_2 Z _
  obtain ⟨U, h_intro_91, m, c, a, S, hainj, h_embedding_2, h_gauss_emb_2, hZU⟩ := morphism_evaluation_at_points.elim_2 hw
  obtain ⟨U₀, h_affine_open, w_in_preimage, h_subset_10⟩ := exists_isAffineOpen_mem_and_subset h_intro_91
  have ideal_sheaf_restrict_3 : ideal_sheaf_data_restrict Z U₀ = (c.restrict_embedding_to_smaller_subalgebra h_subset_10).pullback_ideal S :=
    section_restriction_compat h_subset_10 c Z S hZU
  have none_implies_prop : ∀ (i : ℕ) (hi : i < E.length), a i = none →
      ideal_sheaf_data_restrict (E[i]'hi) U₀ = ⊤ := fun i hi h =>
    section_top_restriction_top _ h_subset_10 (h_embedding_2 i hi h)
  have h_indexed_some_fin : ∀ (i : ℕ) (hi : i < E.length) (t : Fin m), a i = some t →
      ideal_sheaf_data_restrict (E[i]'hi) U₀ = (c.restrict_embedding_to_smaller_subalgebra h_subset_10).pullback_ideal {t} := fun i hi t h =>
    section_restriction_compat h_subset_10 c _ _ (h_gauss_emb_2 i hi t h)
  have a_not_in_s : ∀ (i : ℕ) (hi : i < E.length) (t : Fin m), a i = some t → t ∉ S := by
    intro i hi t hat htS
    have h_e_bounded : (E[i]'hi).ideal ⟨U₀, h_affine_open⟩ ≤ Z.ideal ⟨U₀, h_affine_open⟩ := by
      rw [(c.restrict_embedding_to_smaller_subalgebra h_subset_10).ideal_sheaf_data_span h_affine_open _ _ (h_indexed_some_fin i hi t hat),
        (c.restrict_embedding_to_smaller_subalgebra h_subset_10).ideal_sheaf_data_span h_affine_open _ _ ideal_sheaf_restrict_3,
        Finset.coe_singleton, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨t, Finset.mem_coe.mpr htS, rfl⟩
    refine hcomp (E[i]'hi) (List.getElem_mem hi) (irreducibleComponent y)
      (irreducibleComponent_mem_irreducibleComponents y) ?_
    refine continuous_irreducible_extension isIrreducible_irreducibleComponent
      (U₀.2.preimage hcont) ⟨y, mem_irreducibleComponent, ?_⟩ hcont
      (E[i]'hi).support.2 ?_
    · show (T.ι ≫ Z.subschemeι).base y ∈ (U₀ : Set ↥W)
      rw [hbase y]
      exact w_in_preimage
    · rintro _ ⟨z, ⟨-, hz⟩, rfl⟩
      have base_in_open : (T.ι ≫ Z.subschemeι).base z ∈ U₀ := hz
      have h_z_eq : (T.ι ≫ Z.subschemeι).base z ∈ Z.support := by
        rw [hbase z]
        exact subscheme_base_in_support_ideal_sheaf_smooth_resolution_2 Z _
      exact (ideal_sheaf_support_affine_char _ h_affine_open base_in_open).mpr
        (fun f hf => (ideal_sheaf_support_affine_char Z h_affine_open base_in_open).mp h_z_eq f (h_e_bounded hf))
  have hyV : y ∈ T.ι ⁻¹ᵁ (Z.subschemeι ⁻¹ᵁ U₀) := w_in_preimage
  obtain ⟨U₁, affine_open_mem, h_affine_open_3, h_subset_9⟩ := exists_isAffineOpen_mem_and_subset hyV
  set d := (c.restrict_embedding_to_smaller_subalgebra h_subset_10).chart_restrict_ideal_sheaf_smooth_resolution_3 h_affine_open Z S ideal_sheaf_restrict_3 with hd
  set d' := d.tale_data_pullback T.ι with hd'
  refine ⟨U₁, affine_open_mem, h_affine_open_3, m - S.card, d'.restrict_embedding_to_smaller_subalgebra h_subset_9,
    fun i => (a i).bind (complement_index m S), ?_, ?_⟩
  · intro i hi
    constructor
    · intro hnone
      have h_twisted_none : (a i).bind (complement_index m S) = none := hnone
      have ha : a i = none :=
        bind_none_implies_none m S (a i) (fun t ht => a_not_in_s i hi t ht) h_twisted_none
      have h1 := none_implies_prop i hi ha
      have h2 : ideal_sheaf_data_restrict ((E[i]'hi).comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U₀) = ⊤ :=
        comap_preserves_trivial_ideal Z U₀ _ h1
      have h3 : ideal_sheaf_data_restrict (((E[i]'hi).comap Z.subschemeι).comap T.ι)
          (T.ι ⁻¹ᵁ (Z.subschemeι ⁻¹ᵁ U₀)) = ⊤ :=
        ideal_sheaf_top_comap T.ι _ _ h2
      have h4 := section_top_restriction_top _ h_subset_9 h3
      rw [Scheme.IdealSheafData.comap_comp]
      exact h4
    · intro j hj
      have hj' : (a i).bind (complement_index m S) = some j := hj
      have ha : a i = some (fin_compl_order_embedding m S j) := bind_some_implies_preimage m S (a i) j hj'
      have h1 := h_indexed_some_fin i hi _ ha
      have h2 : ideal_sheaf_data_restrict ((E[i]'hi).comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U₀)
          = d.pullback_ideal {j} :=
        (c.restrict_embedding_to_smaller_subalgebra h_subset_10).comap_ideal_sheaf_singleton h_affine_open Z S ideal_sheaf_restrict_3 j _ h1
      have h3 : ideal_sheaf_data_restrict (((E[i]'hi).comap Z.subschemeι).comap T.ι)
          (T.ι ⁻¹ᵁ (Z.subschemeι ⁻¹ᵁ U₀)) = d'.pullback_ideal {j} :=
        ideal_sheaf_comap_etale_data d T.ι _ _ h2
      have h4 := section_restriction_compat h_subset_9 d' _ _ h3
      rw [Scheme.IdealSheafData.comap_comp]
      exact h4
  · intro i i' hi hi' j hj hj'
    have h_val_lt_one_3 : (a i).bind (complement_index m S) = some j := hj
    have h_j_eq_comp : (a i').bind (complement_index m S) = some j := hj'
    exact hainj i hi i' hi' (fin_compl_order_embedding m S j) (bind_some_implies_preimage m S (a i) j h_val_lt_one_3)
      (bind_some_implies_preimage m S (a i') j h_j_eq_comp)

theorem tale_data_smooth_with_ideal_membership (q : W ⟶ Spec (CommRingCat.of k)) [Smooth q]
    (E : List W.IdealSheafData) (h_covering_10 : tale_covering_condition q E) (Z : W.IdealSheafData)
    (morphism_evaluation_at_points : locally_generated_by_chart q Z E) (T : Z.subscheme.Opens)
    (h_is_closed_8 : IsClosed (T : Set ↥Z.subscheme))
    (hcomp : ∀ D ∈ E, ∀ C ∈ irreducibleComponents ↥T.toScheme,
      ¬ ((T.ι ≫ Z.subschemeι).base '' C ⊆ (D.support : Set ↥W)))
    (y : ↥T.toScheme) :
    ∃ (U : T.toScheme.Opens) (hU : IsAffineOpen U) (hy : y ∈ U) (n : ℕ)
      (c : tale_chart_data (T.ι ≫ (Z.subschemeι ≫ q)) U n) (γ : ℕ → Option (Fin n)),
      (∀ i, ∀ hi : i < E.length,
        (γ i = none → ideal_sheaf_data_restrict ((E[i]'hi).comap (T.ι ≫ Z.subschemeι)) U = ⊤) ∧
          ∀ j, γ i = some j →
            ideal_sheaf_data_restrict ((E[i]'hi).comap (T.ι ≫ Z.subschemeι)) U = c.pullback_ideal {j}) ∧
      (∀ i i', i < E.length → i' < E.length → ∀ j, γ i = some j → γ i' = some j → i = i') ∧
      (∀ i, i < E.length → ∀ j, γ i = some j → c.mv_polynomial_var_image j ∈ (hU.primeIdealOf ⟨y, hy⟩).asIdeal) := by
  classical
  obtain ⟨U, hU, hy, n, c, γ, hdesc, hinj⟩ :=
    tale_data_on_subscheme_open q E Z morphism_evaluation_at_points T hcomp y
  have hlen : (E.map fun D : W.IdealSheafData => D.comap (T.ι ≫ Z.subschemeι)).length
      = E.length := by
    simp
  have h_local_bound_6 : ∀ i, ∀ hi : i < (E.map fun D : W.IdealSheafData =>
        D.comap (T.ι ≫ Z.subschemeι)).length,
      (γ i = none → ideal_sheaf_data_restrict ((E.map fun D : W.IdealSheafData =>
          D.comap (T.ι ≫ Z.subschemeι))[i]'hi) U = ⊤) ∧
        ∀ j, γ i = some j → ideal_sheaf_data_restrict ((E.map fun D : W.IdealSheafData =>
          D.comap (T.ι ≫ Z.subschemeι))[i]'hi) U = c.pullback_ideal {j} := by
    intro i hi
    have hi' : i < E.length := by rwa [hlen] at hi
    obtain ⟨hA, hB⟩ := hdesc i hi'
    simp only [List.getElem_map]
    exact ⟨hA, hB⟩
  have coeff_zero_injective : ∀ i i', i < (E.map fun D : W.IdealSheafData =>
      D.comap (T.ι ≫ Z.subschemeι)).length →
      i' < (E.map fun D : W.IdealSheafData => D.comap (T.ι ≫ Z.subschemeι)).length →
      ∀ j, γ i = some j → γ i' = some j → i = i' := by
    intro i i' hi hi' j h1 h2
    rw [hlen] at hi hi'
    exact hinj i i' hi hi' j h1 h2
  obtain ⟨U', hU', hy', n', c', γ', h1, h2, h3⟩ :=
    tale_data_local_refinement
      (E.map fun D : W.IdealSheafData => D.comap (T.ι ≫ Z.subschemeι)) y U hU hy c γ
      h_local_bound_6 coeff_zero_injective
  refine ⟨U', hU', hy', n', c', γ', ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < (E.map fun D : W.IdealSheafData =>
        D.comap (T.ι ≫ Z.subschemeι)).length := by
      rw [hlen]; exact hi
    obtain ⟨hA, hB⟩ := h1 i hi'
    simp only [List.getElem_map] at hA hB
    exact ⟨hA, hB⟩
  · intro i i' hi hi' j hj hj'
    exact h2 i i' (by rw [hlen]; exact hi) (by rw [hlen]; exact hi') j hj hj'
  · intro i hi j hj
    exact h3 i (by rw [hlen]; exact hi) j hj

end section_name_49

end ideal_sheaf_smooth_resolution
