import Results.Four
import G4HervayValue

namespace MelissenStatement

/-- In any nondegenerate Euclidean triangle, the true sequential largest-disc
algorithm can continue for four steps, and every tie branch attains the
maximum total area among four positive-radius discs. -/
theorem melissen_four_totalStrong_verified : MelissenFourTotalStrong :=
  G4Kites.fourTotalStrong_of_pinned_hervay_upper Malfatti.Statement.euclideanMelissen_four

end MelissenStatement
