import OysterPriceSet000
import OysterPriceSet001
import OysterPriceSet002
import OysterPriceSet003
import OysterPriceSet004
import OysterPriceSet005
import OysterPriceSet006
import OysterPriceSet007
import OysterPriceSet008
import OysterPriceSet009
import OysterPriceSet010
import OysterPriceSet011
import OysterPriceSet012
import OysterPriceSet013
import OysterPriceSet014
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterPricesOK : Span ticket 0 45362:=
  (spanJoin (spanJoin (spanJoin OysterPriceSet000OK (spanJoin OysterPriceSet001OK OysterPriceSet002OK)) (spanJoin (spanJoin OysterPriceSet003OK OysterPriceSet004OK) (spanJoin OysterPriceSet005OK OysterPriceSet006OK))) (spanJoin (spanJoin (spanJoin OysterPriceSet007OK OysterPriceSet008OK) (spanJoin OysterPriceSet009OK OysterPriceSet010OK)) (spanJoin (spanJoin OysterPriceSet011OK OysterPriceSet012OK) (spanJoin OysterPriceSet013OK OysterPriceSet014OK))))
#print axioms OysterPricesOK
end K3.Oyster
