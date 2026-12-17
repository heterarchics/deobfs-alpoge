module
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

namespace bounded_height_framework.ring_localization_derivation



def fraction_ring_of_comm_ring (A : Type) [CommRing A] : Type := FractionRing A

variable (k A : Type) [CommRing k] [CommRing A] [IsDomain A] [Algebra k A]

noncomputable instance : Field (fraction_ring_of_comm_ring A) := inferInstanceAs (Field (FractionRing A))

noncomputable instance : Algebra A (fraction_ring_of_comm_ring A) := inferInstanceAs (Algebra A (FractionRing A))

instance : IsFractionRing A (fraction_ring_of_comm_ring A) := inferInstanceAs (IsFractionRing A (FractionRing A))

noncomputable abbrev fraction_ring_of_comm_ring.fraction_ring_k_algebra : Algebra k (fraction_ring_of_comm_ring A) :=
  ((algebraMap A (fraction_ring_of_comm_ring A)).comp (algebraMap k A)).toAlgebra

end bounded_height_framework.ring_localization_derivation
